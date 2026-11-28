"""Scalable pipeline for arbitrary N (neighbour lists only; no O(N^2) step).

``solve_any(n, ...)``:

1. **global stage**: random start (icosahedral single-crystal start for
   N >= 2000, E12) -> truncated Riesz s-energy (s = 3 by
   default; E7: low-s energy before the max-min surrogate gives better basins
   at N >= 512) -> sparse LSE at relative temperature;
2. **polish**: LP-free LSE continuation (E6: as good as the SLP polish and
   2.5x faster at N = 1024);
3. **escape** (optional, while time remains): *patch hopping* — perturb the
   k nearest neighbours of a random centre, re-solve warm-started, accept if
   the true max-min improves (hypothesis H, E9).

For small N the dense methods (``lse``, ``bh_mix``) remain better; see
``docs/BENCHMARKS.md``.  Nothing here uses known configurations.
"""

from __future__ import annotations

import math
import time

import numpy as np
from scipy.spatial import cKDTree

from ..geometry import normalize, tangent_project
from ..initialization import make_init
from ..objectives import BudgetExhausted, Counter
from ..sparse import (lse_continuation_polish, lse_sparse, max_dot_sparse, riesz_sparse,
                      slp_polish_sparse)


def global_stage(X0, counter: Counter, riesz_s: float | None = 3.0, t_rel: float = 0.02):
    X = X0
    if riesz_s:
        X = riesz_sparse(X, counter, s=riesz_s)
    return lse_sparse(X, counter, t=-t_rel)


def polish(X, counter: Counter, lp: bool = False):
    X = lse_continuation_polish(X, counter)
    if lp:
        X = slp_polish_sparse(X, counter)
    return X


def patch_perturb(X: np.ndarray, rng: np.random.Generator, k: int, sigma: float,
                  centre: int | None = None) -> np.ndarray:
    """Tangent Gaussian displacement (scale ``sigma`` radians) of the ``k``
    nearest points to a centre (random, or given)."""
    i = int(rng.integers(len(X))) if centre is None else centre
    _, nb = cKDTree(X).query(X[i], k=min(k, len(X)))
    D = np.zeros_like(X)
    D[nb] = sigma * rng.standard_normal((len(np.atleast_1d(nb)), 3))
    return normalize(X + tangent_project(X, D))


def worst_centre(X: np.ndarray) -> int:
    """A point of the closest pair."""
    _, idx = cKDTree(X).query(X, k=2)
    d = np.einsum("ij,ij->i", X, X[idx[:, 1]])
    return int(np.argmax(d))


def patch_hopping(X, counter: Counter, rng: np.random.Generator, k: int = 30, sigma_rel: float = 0.5,
                  worst_prob: float = 0.5, t_rel: float = 0.02, history: list | None = None,
                  hop_t_rel: tuple = (1e-3, 1e-5)):
    """Hypothesis H.  Greedy patch hopping until the budget raises.  The
    local re-solve is global (all points free) but warm-started, so it
    converges in few iterations; only the perturbation is local.  Half of
    the centres are at the closest pair (``worst_prob``)."""
    f = max_dot_sparse(X)
    try:
        while True:
            th = math.acos(max(-1.0, min(1.0, f)))
            c = worst_centre(X) if rng.random() < worst_prob else None
            Y = patch_perturb(X, rng, k, sigma_rel * th, c)
            Y = lse_sparse(Y, counter, t=-t_rel, maxiter=1000)
            Y = lse_continuation_polish(Y, counter, t_rel=hop_t_rel)
            g = max_dot_sparse(Y, counter)
            if history is not None:
                history.append((counter.elapsed(), g, f))
            if g < f:
                X, f = Y, g
    except BudgetExhausted:
        pass
    return X


ICOSAHEDRAL_FROM_N = 2000  # E12: icosahedral start better at every N >= 2048 tried, mixed at <= 1500


def solve_any(n: int, seed: int = 0, max_time: float | None = None, riesz_s: float | None = 3.0,
              t_rel: float = 0.02, hop: bool = True, lp_polish: bool = False, k: int = 30,
              init: str | None = None):
    """Blind solver for any N >= 2 (time-bounded).  Returns ``(X, info)``."""
    rng = np.random.default_rng(seed)
    t0 = time.perf_counter()
    counter = Counter(max_time=max_time)
    init = init or ("icosahedral" if n >= ICOSAHEDRAL_FROM_N else "random")
    X = make_init(init, n, rng)
    if n <= 3:
        from .local import lse_lbfgs, slp_polish
        X = slp_polish(lse_lbfgs(X, Counter()), Counter())
        return X, {"stage_deg": None, "hops": 0, "time": time.perf_counter() - t0}
    X = global_stage(X, Counter(), riesz_s, t_rel)
    X = lse_continuation_polish(X, Counter(), t_rel=(1e-2, 1e-3, 1e-5))
    stage = math.degrees(math.acos(min(1.0, max_dot_sparse(X))))
    hist: list = []
    if hop and max_time is not None and counter.elapsed() < max_time:
        X = patch_hopping(X, counter, rng, k=k, t_rel=t_rel, history=hist)
    X = polish(X, Counter(), lp_polish)  # final full polish
    return X, {"init": init, "stage_deg": stage, "hops": len(hist), "accepted": int(sum(g < f for _, g, f in hist)),
               "time": time.perf_counter() - t0}
