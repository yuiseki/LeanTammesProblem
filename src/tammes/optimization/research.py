"""Research-loop variants (hypotheses A–E in docs/RESEARCH_LOG.md).

These are candidates, not established improvements.  Each is benchmarked
against the baselines under the same sweep budget; variants that do not help
are moved to ``experiments/``.
"""

from __future__ import annotations

import math

import numpy as np

from ..geometry import normalize, random_rotation, distance_signature
from ..initialization import add_point, deepest_hole, make_init
from ..objectives import BudgetExhausted, Counter, max_dot_counted
from .global_search import SearchTrace, local_solve, perturb
from .local import _lbfgs_on_sphere, slp_polish
from ..objectives import lse_value_grad, riesz_log_energy_value_grad


# ---------------------------------------------------------------- A: continuation
def lse_continuation(X0, counter: Counter, t0: float = 0.1, t1: float = 1e-4, stages: int = 6,
                     maxiter: int = 500, gtol: float = 1e-10):
    """Homotopy in the LSE temperature: t0 -> t1 geometrically, warm-started."""
    X = normalize(X0)
    for t in np.geomspace(t0, t1, stages):
        X = _lbfgs_on_sphere(lambda Y, t=t: lse_value_grad(Y, t, counter), X, maxiter, gtol)
        counter.check()
    return X


def riesz_continuation(X0, counter: Counter, s0: float = 2.0, s1: float = 512.0, stages: int = 6,
                       maxiter: int = 500, gtol: float = 1e-10):
    """Homotopy in the Riesz exponent: s0 -> s1 geometrically, warm-started."""
    X = normalize(X0)
    for s in np.geomspace(s0, s1, stages):
        X = _lbfgs_on_sphere(lambda Y, s=s: riesz_log_energy_value_grad(Y, s, counter), X, maxiter, gtol)
        counter.check()
    return X


# ---------------------------------------------------------------- B: contact-aware early switch
def lse_short_then_slp(X0, counter: Counter, t: float = 1e-2, maxiter: int = 200):
    """Coarse smoothing only (large t, few iterations), then let the LP-based
    active-set polish do the precise work.  The polish is applied by
    ``local_solve``; this function is the surrogate stage."""
    return _lbfgs_on_sphere(lambda Y: lse_value_grad(Y, t, counter), X0, maxiter, 1e-8)


# ---------------------------------------------------------------- A2: temperature portfolio
def _start_uniform(X0: np.ndarray) -> float:
    """A deterministic number in [0, 1) derived from the start configuration
    (so the portfolio is reproducible from the run seed without threading an
    extra generator through the local-solver interface)."""
    v = abs(float(np.sum(X0 * np.arange(1, X0.size + 1).reshape(X0.shape)))) * 1e6
    return v - math.floor(v)


def lse_portfolio(X0, counter: Counter, t_min: float = 1e-3, t_max: float = 3e-2, maxiter: int = 3000):
    """LSE at a temperature drawn log-uniformly in [t_min, t_max] per start.
    Motivation (E2): different temperatures select different basins, and
    each fixed temperature fails on a different set of N."""
    u = _start_uniform(X0)
    t = t_min * (t_max / t_min) ** u
    return _lbfgs_on_sphere(lambda Y: lse_value_grad(Y, t, counter), X0, maxiter, 1e-12)


def solver_portfolio(X0, counter: Counter, p_slsqp: float = 0.2):
    """Hypothesis A3 (E5): methods fail on different N one level above the
    temperature, so mix local *solvers*: SLSQP on a fraction ``p_slsqp`` of
    starts, the LSE temperature portfolio otherwise (deterministic choice
    from the start, like ``lse_portfolio``)."""
    from .local import slsqp
    u = _start_uniform(X0[::-1])  # independent of the temperature draw
    if u < p_slsqp:
        return slsqp(X0, counter)
    return lse_portfolio(X0, counter)


EXTRA_LOCAL = {
    "solver_mix": solver_portfolio,
    "lse_mix": lse_portfolio,
    "lse_t3e-3": lambda X0, c: _lbfgs_on_sphere(lambda Y: lse_value_grad(Y, 3e-3, c), X0, 3000, 1e-12),
    "lse_t1e-2": lambda X0, c: _lbfgs_on_sphere(lambda Y: lse_value_grad(Y, 1e-2, c), X0, 3000, 1e-12),
    "lse_t3e-2": lambda X0, c: _lbfgs_on_sphere(lambda Y: lse_value_grad(Y, 3e-2, c), X0, 3000, 1e-12),
    "lse_cont": lse_continuation,
    "riesz_cont": riesz_continuation,
    "lse_short": lse_short_then_slp,
}


# ---------------------------------------------------------------- D: structured perturbations
def remove_reinsert(X: np.ndarray, rng: np.random.Generator, k: int = 1, mode: str = "contact") -> np.ndarray:
    """Remove ``k`` points and reinsert each at the deepest hole.

    mode="contact": remove points involved in the closest pairs (most
    constrained); mode="random": uniform choice.
    """
    X = X.copy()
    n = len(X)
    for _ in range(k):
        if mode == "contact":
            G = X @ X.T
            np.fill_diagonal(G, -np.inf)
            rowmax = G.max(axis=1)
            cand = np.flatnonzero(rowmax >= rowmax.max() - 1e-6)
            i = int(rng.choice(cand))
        else:
            i = int(rng.integers(n))
        Y = np.delete(X, i, axis=0)
        X = np.vstack([Y, deepest_hole(Y, rng, samples=4000)])
    return X


def local_patch_perturb(X: np.ndarray, rng: np.random.Generator, sigma: float, size: int = 4) -> np.ndarray:
    """Strong perturbation of a random point and its ``size-1`` nearest
    neighbours (a contact-graph neighbourhood)."""
    i = int(rng.integers(len(X)))
    nb = np.argsort(-(X @ X[i]))[:size]
    D = np.zeros_like(X)
    D[nb] = sigma * rng.standard_normal((len(nb), 3))
    return normalize(X + D - np.sum(D * X, axis=1, keepdims=True) * X)


def basin_hopping_structured(n, rng, counter, hops: int = 10**9, local: str = "lse", local_fn=None,
                             move: str = "remove_reinsert", temperature: float = 2e-3, X0=None,
                             trace: SearchTrace | None = None, init: str = "random"):
    """Basin hopping with a structured move (D).  ``move`` in
    {"remove_reinsert", "remove_reinsert_random", "patch", "mixed"}."""
    trace = trace or SearchTrace()

    def solve(Y):
        if local_fn is not None:
            counter.check()
            return slp_polish(local_fn(Y, counter), counter)
        return local_solve(Y, counter, local)

    try:
        X = solve(make_init(init, n, rng) if X0 is None else X0)
        f = max_dot_counted(X)
        trace.offer(X, f, counter)
        while hops > 0:
            hops -= 1
            th = math.acos(max(-1.0, min(1.0, f)))
            m = move if move != "mixed" else ["remove_reinsert", "patch", "gauss"][int(rng.integers(3))]
            if m == "remove_reinsert":
                Y0 = remove_reinsert(X, rng, k=1 + int(rng.integers(2)), mode="contact")
            elif m == "remove_reinsert_random":
                Y0 = remove_reinsert(X, rng, k=1 + int(rng.integers(2)), mode="random")
            elif m == "patch":
                Y0 = local_patch_perturb(X, rng, sigma=0.7 * th, size=4)
            else:
                Y0 = perturb(X, rng, 0.5 * th)
            Y = solve(Y0)
            g = max_dot_counted(Y)
            trace.offer(Y, g, counter)
            if g < f or rng.random() < math.exp(-(g - f) / temperature):
                X, f = Y, g
    except BudgetExhausted:
        pass
    return trace


# ---------------------------------------------------------------- C: cross-N transfer
def transfer_chain(ns, rng, counter_factory, per_n_sweeps: int, local: str = "lse"):
    """Solve N = ns[0], ns[1], ... in order, seeding each N with add_point of
    the best (N-1) result (blind: the chain starts from random)."""
    out = {}
    prev = None
    for n in ns:
        c = counter_factory(per_n_sweeps)
        tr = SearchTrace()
        try:
            if prev is not None and len(prev) == n - 1:
                X = local_solve(add_point(prev, rng), c, local)
                tr.offer(X, max_dot_counted(X), c)
            from .global_search import basin_hopping
            basin_hopping(n, rng, c, hops=10**9, local=local, X0=tr.best_X, trace=tr)
        except BudgetExhausted:
            pass
        out[n] = (tr, c)
        prev = tr.best_X
    return out


# ---------------------------------------------------------------- E: population modulo symmetries
def _plane_crossover(A: np.ndarray, B: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    """Cut both parents with a random plane through the origin (B randomly
    rotated first: parents are only defined up to O(3)), take A's points on one
    side and B's on the other, and repair the count with add/delete."""
    n = len(A)
    B = B @ random_rotation(rng).T
    u = normalize(rng.standard_normal((1, 3)))[0]
    C = np.vstack([A[A @ u >= 0], B[B @ u < 0]])
    while len(C) > n:  # drop one point of the closest pair
        G = C @ C.T
        np.fill_diagonal(G, -np.inf)
        i, _ = np.unravel_index(np.argmax(G), G.shape)
        C = np.delete(C, i, axis=0)
    while len(C) < n:
        C = np.vstack([C, deepest_hole(C, rng, samples=4000)])
    return C


def population_search(n, rng, counter, pop_size: int = 8, local: str = "lse", p_cross: float = 0.5,
                      trace: SearchTrace | None = None, decimals: int = 7):
    """Steady-state memetic search: population of distinct local optima
    (distinct modulo rotations, reflections and permutations via the sorted
    inner-product signature); offspring by plane crossover or a basin-hopping
    move; an offspring replaces the worst member if it is better and new."""
    trace = trace or SearchTrace()
    pop: list[tuple[float, np.ndarray, tuple]] = []
    try:
        while len(pop) < pop_size:
            X = local_solve(make_init("random", n, rng), counter, local)
            f = max_dot_counted(X)
            trace.offer(X, f, counter)
            sig = distance_signature(X, decimals)
            if all(sig != s for _, _, s in pop):
                pop.append((f, X, sig))
        while True:
            pop.sort(key=lambda t: t[0])
            if rng.random() < p_cross:
                a, b = rng.choice(len(pop), size=2, replace=False)
                Y0 = _plane_crossover(pop[a][1], pop[b][1], rng)
            else:
                a = int(rng.integers(len(pop)))
                th = math.acos(max(-1.0, min(1.0, pop[a][0])))
                Y0 = perturb(pop[a][1], rng, 0.5 * th)
            Y = local_solve(Y0, counter, local)
            g = max_dot_counted(Y)
            trace.offer(Y, g, counter)
            sig = distance_signature(Y, decimals)
            if g < pop[-1][0] and all(sig != s for _, _, s in pop):
                pop[-1] = (g, Y, sig)
    except BudgetExhausted:
        pass
    return trace
