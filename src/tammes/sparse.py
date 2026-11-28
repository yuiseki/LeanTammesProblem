"""Neighbour-list (sparse) versions of the objectives and the SLP polish.

The dense code in :mod:`tammes.objectives` builds the full Gram matrix:
O(N^2) time and memory per evaluation, which stops at N of a few thousand.
For a configuration with minimum angle θ only O(N) pairs are within a small
multiple of θ, and only those matter for

* the true objective ``max_dot`` (attained by nearest neighbours),
* the LogSumExp surrogate at small temperature ``t`` (pairs with
  ``d_ij < max_dot - K t`` have weight ``< exp(-K)``),
* the overlap penalty ``sum (d_ij - c)_+^2`` (only pairs with ``d_ij > c``),
* the linearised constraints of the SLP polish (only pairs that can become
  maximal inside the trust region).

Pairs are found with ``scipy.spatial.cKDTree`` on chord distance
(``|x_i - x_j|^2 = 2 - 2 d_ij``), rebuilt at every evaluation: O(N log N).
Each evaluation counts as one unit in :class:`~tammes.objectives.Counter`
(``nfev``/``ngev``/``nlp`` as before), but a unit now costs O(N log N), not
O(N^2); budgets across the two implementations are compared by time.

Precision: the dot products of the returned pairs are recomputed from the
coordinates, so ``max_dot_sparse`` agrees with the dense value to rounding
(tested), provided the nearest pair is among the ``k`` nearest neighbours,
which holds by definition.
"""

from __future__ import annotations

import math

import numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse import coo_matrix
from scipy.spatial import cKDTree

from .geometry import normalize, tangent_project
from .objectives import BudgetExhausted, Counter


def _chord(c: float) -> float:
    """Chord length of the angle with cosine ``c``."""
    return math.sqrt(max(0.0, 2.0 - 2.0 * min(1.0, max(-1.0, c))))


def max_dot_sparse(X: np.ndarray, counter: Counter | None = None, tree: cKDTree | None = None) -> float:
    if counter is not None:
        counter.check()
        counter.nfev += 1
    if len(X) < 2:
        return -1.0
    tree = tree or cKDTree(X)
    _, idx = tree.query(X, k=2)
    j = idx[:, 1]
    return float(np.max(np.einsum("ij,ij->i", X, X[j])))


def pairs_above(X: np.ndarray, c: float, tree: cKDTree | None = None):
    """All unordered pairs ``i < j`` with ``<x_i, x_j> >= c`` (up to rounding
    at the boundary) and their inner products."""
    tree = tree or cKDTree(X)
    P = tree.query_pairs(_chord(c) * (1 + 1e-12) + 1e-15, output_type="ndarray")
    if len(P) == 0:
        return np.empty(0, int), np.empty(0, int), np.empty(0)
    i, j = P[:, 0], P[:, 1]
    d = np.einsum("ij,ij->i", X[i], X[j])
    keep = d >= c
    return i[keep], j[keep], d[keep]


def lse_value_grad_sparse(X: np.ndarray, t: float, counter: Counter | None = None, K: float = 36.0):
    """LogSumExp over pairs within ``K t`` of the current maximum
    (neglected weights ``< exp(-K) ≈ 2e-16`` relative).  Same scale and
    gradient formula as :func:`tammes.objectives.lse_value_grad`."""
    if counter is not None:
        counter.check()
        counter.ngev += 1
    tree = cKDTree(X)
    f = max_dot_sparse(X, tree=tree)
    i, j, d = pairs_above(X, f - K * t, tree)
    z = (d - f) / t
    e = np.exp(z)
    s = e.sum()
    w = e / s
    G = np.zeros_like(X)
    np.add.at(G, i, w[:, None] * X[j])
    np.add.at(G, j, w[:, None] * X[i])
    return f + t * math.log(s), G


def overlap_value_grad(X: np.ndarray, c: float, counter: Counter | None = None):
    """Overlap penalty for target cosine ``c``: ``E = sum_{i<j} (d_ij - c)_+^2``.
    ``E = 0`` iff every pair has angle ``>= arccos c`` (feasible), so the
    feasibility problem at fixed angle is a smooth (C^1) unconstrained
    problem whose cost depends only on overlapping pairs."""
    if counter is not None:
        counter.check()
        counter.ngev += 1
    i, j, d = pairs_above(X, c)
    v = d - c
    G = np.zeros_like(X)
    np.add.at(G, i, (2 * v)[:, None] * X[j])
    np.add.at(G, j, (2 * v)[:, None] * X[i])
    return float(np.sum(v * v)), G


def target_scale(n: int) -> float:
    """``1 - cos θ_FT(n)``: the inner-product scale of neighbouring pairs."""
    from .known import fejes_toth_bound_deg
    return 1.0 - math.cos(math.radians(fejes_toth_bound_deg(n)))


def lbfgs_sphere(fg, X0: np.ndarray, maxiter: int, gtol: float = 1e-12, ftol: float = 1e-15):
    """L-BFGS on ``x = y/|y|`` (same as :func:`local._lbfgs_on_sphere`)."""
    n = len(X0)
    best = {"X": normalize(X0), "f": np.inf}

    def fun(y):
        Y = y.reshape(n, 3)
        nr = np.linalg.norm(Y, axis=1, keepdims=True)
        X = Y / nr
        f, G = fg(X)
        if f < best["f"]:
            best["f"], best["X"] = f, X.copy()
        return f, (tangent_project(X, G) / nr).ravel()

    try:
        res = minimize(fun, normalize(X0).ravel(), jac=True, method="L-BFGS-B",
                       options={"maxiter": maxiter, "gtol": gtol, "ftol": ftol, "maxcor": 20})
        return normalize(res.x.reshape(n, 3))
    except BudgetExhausted:
        return best["X"]


def lse_sparse(X0, counter: Counter, t: float = 1e-3, maxiter: int = 3000):
    """LSE surrogate with neighbour lists.  For large N the useful
    temperature scales with the target angle (neighbouring inner products
    differ by O(θ²)), so ``t`` may be given relative: ``t < 0`` means
    ``|t| * (1 - cos θ_FT(N))`` with the Fejes Tóth bound θ_FT (an N-generic
    scale, not a known solution; scaling by the *start* would give a useless
    t ≈ 0 for random starts, observed in E6)."""
    if t < 0:
        t = -t * target_scale(len(X0))
    return lbfgs_sphere(lambda Y: lse_value_grad_sparse(Y, t, counter), X0, maxiter)


def slp_polish_sparse(X0, counter: Counter, r0: float | None = None, rmin: float = 1e-13,
                      maxiter: int = 400, verbose: bool = False, lp_method: str = "highs-ipm"):
    """The SLP trust-region polish of :func:`local.slp_polish` with candidate
    pairs from the KD-tree.  Identical acceptance rule (true max over all
    pairs must decrease).  The LP is solved with HiGHS interior point by
    default: 4-6x faster than dual simplex on these degenerate LPs at
    N = 256..1024 and its central solution moves more points per step (E6).  ``r0`` defaults to a quarter of the minimum chord."""
    X = normalize(X0)
    n = len(X)
    try:
        f = max_dot_sparse(X, counter)
        r = r0 if r0 is not None else 0.25 * _chord(f)
        rmax = 4 * r
        for it in range(maxiter):
            if r < rmin:
                break
            margin = 2 * math.sqrt(3) * r + 3 * r * r + 1e-12
            pi, pj, pd = pairs_above(X, f - 2 * margin)
            m = len(pi)
            rows = np.repeat(np.arange(m), 7)
            cols = np.empty((m, 7), dtype=int)
            vals = np.empty((m, 7))
            for c in range(3):
                cols[:, c] = 3 * pi + c
                vals[:, c] = X[pj, c]
                cols[:, 3 + c] = 3 * pj + c
                vals[:, 3 + c] = X[pi, c]
            cols[:, 6] = 3 * n
            vals[:, 6] = -1.0
            A_ub = coo_matrix((vals.ravel(), (rows, cols.ravel())), shape=(m, 3 * n + 1)).tocsr()
            A_eq = coo_matrix((X.ravel(), (np.repeat(np.arange(n), 3), np.arange(3 * n))),
                              shape=(n, 3 * n + 1)).tocsr()
            c_obj = np.zeros(3 * n + 1)
            c_obj[-1] = 1.0
            lb = np.r_[np.full(3 * n, -r), -np.inf]
            ub = np.r_[np.full(3 * n, r), np.inf]
            counter.check()
            counter.nlp += 1
            res = linprog(c_obj, A_ub=A_ub, b_ub=-pd, A_eq=A_eq, b_eq=np.zeros(n),
                          bounds=np.c_[lb, ub], method=lp_method)
            if res.status != 0:
                r *= 0.5
                continue
            Xn = normalize(X + res.x[:-1].reshape(n, 3))
            fn = max_dot_sparse(Xn, counter)
            if verbose:
                print(f"it={it} r={r:.2e} m={m} f={f:.15f} lp={res.x[-1]:.15f} fn={fn:.15f}")
            if fn < f - 1e-16:
                X, f = Xn, fn
                r = min(r * 2.0, rmax)
            else:
                r *= 0.25
    except BudgetExhausted:
        pass
    return X


def lse_continuation_polish(X0, counter: Counter, t_rel: tuple = (1e-2, 1e-3, 1e-4, 1e-5, 1e-6),
                            maxiter: int = 2000):
    """LP-free polish: warm-started LSE at decreasing relative temperatures.
    ``F_t - max_dot <= t log m`` with ``m`` the number of near pairs, so at
    ``t_rel = 1e-6`` the surrogate optimum is within ~1e-5 relative of a
    max-min stationary point.  Returns the best configuration by the true
    ``max_dot`` (never worse than ``X0``)."""
    X = normalize(X0)
    best, fbest = X, max_dot_sparse(X)
    s = target_scale(len(X))
    try:
        for tr in t_rel:
            X = lbfgs_sphere(lambda Y, t=tr * s: lse_value_grad_sparse(Y, t, counter), X, maxiter)
            f = max_dot_sparse(X, counter)
            if f < fbest:
                best, fbest = X, f
    except BudgetExhausted:
        pass
    return best


def feasibility_search(X0, counter: Counter, shrink: float = 0.5, rounds: int = 60, maxiter: int = 500,
                       tol: float = 1e-14, verbose: bool = False):
    """Hypothesis F: target-angle feasibility by overlap minimisation.

    Keep the best feasible configuration X (true value f).  Propose a target
    cosine ``c = f - delta``; minimise ``E_c = sum (d_ij - c)_+^2`` from X.
    If ``E_c`` reaches 0 (all pairs at angle >= arccos c) the target was
    achieved: accept, and enlarge delta; otherwise keep X, and shrink delta.
    The minimiser of E_c at an infeasible target is still a configuration;
    its true value is checked too (it can improve f without reaching c).

    Every step moves all overlapping pairs at once (unlike the max, which
    only sees the worst pair), and costs O(N log N).
    """
    X = normalize(X0)
    f = max_dot_sparse(X, counter)
    delta = 0.05 * target_scale(len(X))
    try:
        for r in range(rounds):
            if delta < tol:
                break
            c = f - delta
            Y = lbfgs_sphere(lambda Z: overlap_value_grad(Z, c, counter), X, maxiter, gtol=1e-16, ftol=0.0)
            g = max_dot_sparse(Y, counter)
            if verbose:
                print(f"r={r} delta={delta:.3e} f={f:.15f} g={g:.15f} {'acc' if g < f else 'rej'}")
            if g < f:
                X, f = Y, g
                delta *= 1.5 if g <= c + 1e-15 else 1.0
            else:
                delta *= shrink
    except BudgetExhausted:
        pass
    return X


def riesz_value_grad_sparse(X: np.ndarray, s: float, rc: float, counter: Counter | None = None):
    """Truncated Riesz s-energy with a shifted-force cutoff at chord ``rc``:
    ``phi(r) = r^-s - rc^-s + s rc^(-s-1) (r - rc)`` for ``r < rc`` (C^1, so
    L-BFGS sees no jump).  Returns ``(E, dE/dX)``."""
    if counter is not None:
        counter.check()
        counter.ngev += 1
    i, j, d = pairs_above(X, 1.0 - 0.5 * rc * rc)
    r = np.sqrt(np.maximum(2.0 - 2.0 * d, 1e-300))
    E = np.sum(r ** -s - rc ** -s + s * rc ** (-s - 1) * (r - rc))
    dphi = -s * r ** (-s - 1) + s * rc ** (-s - 1)
    coef = dphi * (-1.0 / r)  # dr/dd = -1/r ; d(d_ij)/dx_i = x_j
    G = np.zeros_like(X)
    np.add.at(G, i, coef[:, None] * X[j])
    np.add.at(G, j, coef[:, None] * X[i])
    return float(E), G


def riesz_sparse(X0, counter: Counter, s: float = 6.0, cutoff: float = 3.0, maxiter: int = 3000):
    """Riesz s-energy with neighbour lists; cutoff in units of the Fejes Tóth
    chord (an N-generic length scale)."""
    from .known import fejes_toth_bound_deg
    rc = cutoff * 2 * math.sin(math.radians(fejes_toth_bound_deg(len(X0))) / 2)
    rc = min(rc, 2.0)
    E0 = riesz_value_grad_sparse(normalize(X0), s, rc)[0]
    scale = 1.0 / max(E0, 1e-300)  # keep L-BFGS values O(1)
    return lbfgs_sphere(lambda Y: tuple(v * scale for v in riesz_value_grad_sparse(Y, s, rc, counter)),
                        X0, maxiter, gtol=1e-14)
