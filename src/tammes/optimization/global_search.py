"""Global strategies built on the local optimisers.

All strategies share one :class:`~tammes.objectives.Counter`, so a run can be
stopped by an equal sweep or time budget, and all of them return the best
configuration seen by the true objective ``max_dot`` over all pairs.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field

import numpy as np

from ..geometry import distance_signature, normalize, random_rotation, tangent_project
from ..initialization import make_init
from ..objectives import BudgetExhausted, Counter, max_dot_counted
from .local import LOCAL_METHODS, slp_polish


@dataclass
class SearchTrace:
    best_X: np.ndarray | None = None
    best_f: float = math.inf
    history: list = field(default_factory=list)  # (sweeps, best_f)
    local_optima: list = field(default_factory=list)  # max_dot of each local solve

    def offer(self, X: np.ndarray, f: float, counter: Counter) -> bool:
        self.local_optima.append(f)
        if f < self.best_f - 1e-15:
            self.best_f, self.best_X = f, X.copy()
            self.history.append((counter.sweeps, f, counter.elapsed()))
            return True
        return False


def local_solve(X0, counter, local: str = "lse", polish: bool = True, local_kw: dict | None = None):
    """One local descent: surrogate method, then (optionally) SLP polish.
    Raises BudgetExhausted *before* starting when the budget is spent (the
    local solvers swallow exhaustion mid-run and return their best point)."""
    counter.check()
    X = LOCAL_METHODS[local](X0, counter, **(local_kw or {}))
    if polish and local != "slp":
        X = slp_polish(X, counter)
    return X


def multistart(n, rng, counter, starts: int = 20, init: str = "random", local: str = "lse",
               polish: bool = True, local_kw=None, trace: SearchTrace | None = None):
    trace = trace or SearchTrace()
    try:
        for _ in range(starts):
            X = local_solve(make_init(init, n, rng), counter, local, polish, local_kw)
            trace.offer(X, max_dot_counted(X), counter)
    except BudgetExhausted:
        pass
    return trace


def perturb(X: np.ndarray, rng: np.random.Generator, sigma: float, frac: float = 1.0) -> np.ndarray:
    """Gaussian tangent displacement of a random subset (``frac``) of points."""
    n = len(X)
    k = max(1, int(round(frac * n)))
    idx = rng.choice(n, size=k, replace=False)
    D = np.zeros_like(X)
    D[idx] = sigma * rng.standard_normal((k, 3))
    return normalize(X + tangent_project(X, D))


def basin_hopping(n, rng, counter, hops: int = 100, init: str = "random", local: str = "lse",
                  polish: bool = True, local_kw=None, sigma: float | None = None, frac: float = 1.0,
                  temperature: float = 2e-3, X0=None, trace: SearchTrace | None = None):
    """Wales--Doye basin hopping on the polished max-dot landscape.

    Perturbation: tangent Gaussian of scale ``sigma`` (default: 0.5 x the
    current minimum angle in radians) on a fraction ``frac`` of points.
    Acceptance: Metropolis on ``max_dot`` with temperature ``temperature``.
    """
    trace = trace or SearchTrace()
    try:
        X = local_solve(make_init(init, n, rng) if X0 is None else X0, counter, local, polish, local_kw)
        f = max_dot_counted(X)
        trace.offer(X, f, counter)
        for _ in range(hops):
            s = sigma if sigma is not None else 0.5 * math.acos(max(-1.0, min(1.0, f)))
            Y = local_solve(perturb(X, rng, s, frac), counter, local, polish, local_kw)
            g = max_dot_counted(Y)
            trace.offer(Y, g, counter)
            if g < f or rng.random() < math.exp(-(g - f) / max(temperature, 1e-300)):
                X, f = Y, g
    except BudgetExhausted:
        pass
    return trace


def simulated_annealing(n, rng, counter, steps: int = 200000, init: str = "random", T0: float = 0.02,
                        T1: float = 1e-6, step0: float | None = None, polish: bool = True,
                        trace: SearchTrace | None = None):
    """Single-point-move simulated annealing directly on the nonsmooth
    objective ``max_dot`` (Kirkpatrick et al. 1983).  Geometric cooling from
    ``T0`` to ``T1``; move size shrinks with sqrt(T/T0).  The row maxima are
    updated incrementally (O(n) per move plus an O(n) rescan when needed);
    every ``n`` moves count as one sweep for budgeting.
    """
    trace = trace or SearchTrace()
    X = make_init(init, n, rng)
    G = X @ X.T
    np.fill_diagonal(G, -np.inf)
    rowmax = G.max(axis=1)
    f = float(rowmax.max())
    best_X, best_f = X.copy(), f
    if step0 is None:
        step0 = 0.5 * math.sqrt(4 * math.pi / n)
    try:
        for k in range(steps):
            if k % n == 0:
                counter.check()
                counter.nfev += 1
            T = T0 * (T1 / T0) ** (k / max(1, steps - 1))
            i = int(rng.integers(n))
            s = step0 * math.sqrt(T / T0) + 1e-9
            xi = X[i] + s * rng.standard_normal(3)
            xi /= np.linalg.norm(xi)
            row = X @ xi
            row[i] = -np.inf
            # new rowmax for other points: they either gain row[j] or lose old G[i,j]
            old = G[i].copy()
            newrm = rowmax.copy()
            newrm = np.maximum(newrm, row)
            lost = (old >= rowmax - 1e-15) & (row < old)
            lost[i] = False
            if np.any(lost):
                for j in np.flatnonzero(lost):
                    r = G[j].copy()
                    r[i] = row[j]
                    newrm[j] = r.max()
            newrm[i] = row.max()
            g = float(newrm.max())
            if g <= f or rng.random() < math.exp(-(g - f) / T):
                X[i] = xi
                G[i, :] = row
                G[:, i] = row
                rowmax, f = newrm, g
                if f < best_f:
                    best_f, best_X = f, X.copy()
    except BudgetExhausted:
        pass
    Xb = best_X
    if polish:
        try:
            Xb = slp_polish(Xb, counter)
        except BudgetExhausted:
            pass
    trace.offer(Xb, max_dot_counted(Xb), counter)
    return trace


def distinct_optima(configs: list[np.ndarray], decimals: int = 6) -> dict:
    """Group configurations by invariant distance signature."""
    groups: dict = {}
    for X in configs:
        groups.setdefault(distance_signature(X, decimals), []).append(X)
    return groups


__all__ = ["SearchTrace", "local_solve", "multistart", "basin_hopping", "simulated_annealing",
           "perturb", "distinct_optima", "random_rotation"]
