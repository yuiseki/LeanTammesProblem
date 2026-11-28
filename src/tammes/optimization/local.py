"""Local optimisers.  Each takes an initial configuration ``X0`` (n, 3), a
:class:`~tammes.objectives.Counter` and hyperparameters, and returns a
configuration on the sphere.  Their *internal* objectives differ (smooth
surrogates), but they are always judged by the true ``max_dot`` over all
pairs.  See ``docs/ALGORITHMS.md`` for objectives, constraints, stopping
rules and hyperparameters.
"""

from __future__ import annotations

import math

import numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse import coo_matrix

from ..geometry import normalize, tangent_project
from ..objectives import (
    BudgetExhausted,
    Counter,
    lse_value_grad,
    max_dot_counted,
    riesz_log_energy_value_grad,
)


def _lbfgs_on_sphere(fg, X0: np.ndarray, maxiter: int, gtol: float):
    """Minimise ``fg(X) -> (f, dF/dX)`` over unit vectors with L-BFGS on the
    unconstrained parametrisation ``x = y/|y|`` (chain rule:
    ``df/dy = (I - x x^T) df/dx / |y|``)."""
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
                       options={"maxiter": maxiter, "gtol": gtol, "ftol": 1e-15, "maxcor": 20})
        X = normalize(res.x.reshape(n, 3))
    except BudgetExhausted:
        X = best["X"]
    return X


def lse_lbfgs(X0, counter: Counter, t: float = 1e-3, maxiter: int = 3000, gtol: float = 1e-12):
    """LogSumExp smoothing at fixed temperature ``t``, L-BFGS."""
    return _lbfgs_on_sphere(lambda X: lse_value_grad(X, t, counter), X0, maxiter, gtol)


def riesz_lbfgs(X0, counter: Counter, s: float = 12.0, maxiter: int = 3000, gtol: float = 1e-12):
    """Minimise the (log) Riesz s-energy, L-BFGS.  A surrogate: its minimiser
    is generally not a Tammes optimum for finite s."""
    return _lbfgs_on_sphere(lambda X: riesz_log_energy_value_grad(X, s, counter), X0, maxiter, gtol)


def rgd(X0, counter: Counter, t: float = 1e-3, maxiter: int = 5000, step0: float = 1.0,
        gtol: float = 1e-10):
    """Riemannian gradient descent on the LSE surrogate over (S^2)^n with
    retraction ``x -> x/|x|`` and Armijo backtracking."""
    X = normalize(X0)
    step = step0
    try:
        f, G = lse_value_grad(X, t, counter)
        for _ in range(maxiter):
            g = tangent_project(X, G)
            gn2 = float(np.sum(g * g))
            if math.sqrt(gn2) < gtol:
                break
            while True:
                Xn = normalize(X - step * g)
                fn, Gn = lse_value_grad(Xn, t, counter)
                if fn <= f - 1e-4 * step * gn2 or step < 1e-16:
                    break
                step *= 0.5
            if fn > f:
                break
            X, f, G = Xn, fn, Gn
            step *= 2.0
    except BudgetExhausted:
        pass
    return X


def slsqp(X0, counter: Counter, maxiter: int = 500, ftol: float = 1e-14, pair_margin: float | None = None):
    """Epigraph form solved by SciPy SLSQP (Kraft 1988):

        min t  s.t.  t - <x_i, x_j> >= 0  (pairs),   |x_i|^2 = 1.

    ``pair_margin=None`` uses all n(n-1)/2 pairs (the honest baseline, only
    practical for small n).  A finite margin keeps only pairs with
    ``<x_i,x_j> >= max_dot - margin`` at the start (a contact-aware
    restriction; the returned point is still evaluated on all pairs).
    """
    X0 = normalize(X0)
    n = len(X0)
    iu, ju = np.triu_indices(n, 1)
    d0 = np.einsum("ij,ij->i", X0[iu], X0[ju])
    if pair_margin is not None:
        sel = d0 >= d0.max() - pair_margin
        iu, ju = iu[sel], ju[sel]
    m = len(iu)
    z0 = np.r_[X0.ravel(), d0.max()]

    def obj(z):
        return z[-1]

    def obj_jac(z):
        g = np.zeros_like(z)
        g[-1] = 1.0
        return g

    def ineq(z):
        X = z[:-1].reshape(n, 3)
        counter.check()
        counter.nfev += 1
        return z[-1] - np.einsum("ij,ij->i", X[iu], X[ju])

    def ineq_jac(z):
        X = z[:-1].reshape(n, 3)
        J = np.zeros((m, 3 * n + 1))
        rows = np.arange(m)
        for c in range(3):
            J[rows, 3 * iu + c] = -X[ju, c]
            J[rows, 3 * ju + c] = -X[iu, c]
        J[:, -1] = 1.0
        return J

    def eq(z):
        X = z[:-1].reshape(n, 3)
        return np.sum(X * X, axis=1) - 1.0

    def eq_jac(z):
        X = z[:-1].reshape(n, 3)
        J = np.zeros((n, 3 * n + 1))
        for c in range(3):
            J[np.arange(n), 3 * np.arange(n) + c] = 2 * X[:, c]
        return J

    try:
        res = minimize(obj, z0, jac=obj_jac, method="SLSQP",
                       constraints=[{"type": "ineq", "fun": ineq, "jac": ineq_jac},
                                    {"type": "eq", "fun": eq, "jac": eq_jac}],
                       options={"maxiter": maxiter, "ftol": ftol})
        X = normalize(res.x[:-1].reshape(n, 3))
    except BudgetExhausted:
        return X0
    # keep the better of start and end (SLSQP can end infeasible)
    if max_dot_counted(X) <= max_dot_counted(X0):
        return X
    return X0


def slp_polish(X0, counter: Counter, r0: float = 0.05, rmin: float = 1e-13, maxiter: int = 400,
               verbose: bool = False):
    """Sequential linear programming with a trust region (HiGHS LP).

    Linearise ``<x_i+d_i, x_j+d_j>`` around X for the candidate pairs that can
    become maximal within the trust region, require ``<x_i, d_i> = 0`` and
    ``|d|_inf <= r``, minimise the epigraph variable ``t``, retract with
    ``x -> x/|x|``.  A step is accepted only if the *true* max over all pairs
    decreases; otherwise ``r`` is halved.  Stops when ``r < rmin``.
    """
    X = normalize(X0)
    n = len(X)
    iu, ju = np.triu_indices(n, 1)
    try:
        f = max_dot_counted(X, counter)
        r = r0
        for _ in range(maxiter):
            if r < rmin:
                break
            d = np.einsum("ij,ij->i", X[iu], X[ju])
            margin = 2 * math.sqrt(3) * r + 3 * r * r + 1e-12
            sel = d >= f - 2 * margin
            pi, pj, pd = iu[sel], ju[sel], d[sel]
            m = len(pi)
            # variables: d (3n), t ; constraint rows: x_j.d_i + x_i.d_j - t <= -d_ij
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
            b_ub = -pd
            er = np.repeat(np.arange(n), 3)
            ec = np.arange(3 * n)
            A_eq = coo_matrix((X.ravel(), (er, ec)), shape=(n, 3 * n + 1)).tocsr()
            c_obj = np.zeros(3 * n + 1)
            c_obj[-1] = 1.0
            bounds = [(-r, r)] * (3 * n) + [(None, None)]
            counter.check()
            counter.nlp += 1
            res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.zeros(n),
                          bounds=bounds, method="highs")
            if res.status != 0:
                r *= 0.5
                continue
            Xn = normalize(X + res.x[:-1].reshape(n, 3))
            fn = max_dot_counted(Xn, counter)
            if verbose:
                print(f"r={r:.2e} f={f:.15f} lp={res.x[-1]:.15f} fn={fn:.15f}")
            if fn < f - 1e-16:
                X, f = Xn, fn
                r = min(r * 2.0, 0.2)
            else:
                r *= 0.25
    except BudgetExhausted:
        pass
    return X


LOCAL_METHODS = {
    "lse": lse_lbfgs,
    "rgd": rgd,
    "riesz": riesz_lbfgs,
    "slsqp": slsqp,
    "slp": slp_polish,
}
