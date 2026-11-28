"""Method registry and the single entry point :func:`optimize`."""

from __future__ import annotations

import math

import numpy as np

from ..objectives import Counter
from .global_search import SearchTrace, basin_hopping, multistart, simulated_annealing
from .local import LOCAL_METHODS
from .research import EXTRA_LOCAL, basin_hopping_structured, population_search

LOCAL_METHODS.update(EXTRA_LOCAL)
STRUCTURED_MOVES = {"bh_rr": "remove_reinsert", "bh_rr_random": "remove_reinsert_random",
                    "bh_patch": "patch", "bh_mixed": "mixed"}

GLOBAL_METHODS = ("multistart", "bh", "sa")


def optimize(n: int, method: str = "bh", seed: int = 0, max_sweeps: int | None = None,
             max_time: float | None = None, **kw):
    """Run ``method`` for ``n`` points.  Returns ``(X_best, trace, counter)``.

    method: one of ``multistart`` (kw: local, starts, init, polish),
    ``bh`` (kw: local, hops, init, sigma, frac, temperature, polish),
    ``sa`` (kw: steps, T0, T1, init, polish), or a local method name
    (``lse``, ``rgd``, ``riesz``, ``slsqp``, ``slp``), which is multistart with
    that local solver.
    """
    if n < 2:
        raise ValueError("n must be >= 2")
    rng = np.random.default_rng(seed)
    counter = Counter(max_sweeps=max_sweeps, max_time=max_time)
    trace = SearchTrace()
    if method in LOCAL_METHODS:
        kw.setdefault("starts", 1)
        multistart(n, rng, counter, local=method, trace=trace, **kw)
    elif method == "multistart":
        multistart(n, rng, counter, trace=trace, **kw)
    elif method == "bh":
        basin_hopping(n, rng, counter, trace=trace, **kw)
    elif method in STRUCTURED_MOVES:
        basin_hopping_structured(n, rng, counter, move=STRUCTURED_MOVES[method], trace=trace, **kw)
    elif method == "bh_mix":
        basin_hopping(n, rng, counter, trace=trace, **{"local": "lse_mix", **kw})
    elif method == "bh_solver_mix":
        basin_hopping(n, rng, counter, trace=trace, **{"local": "solver_mix", **kw})
    elif method == "pop":
        population_search(n, rng, counter, trace=trace, **kw)
    elif method == "sa":
        simulated_annealing(n, rng, counter, trace=trace, **kw)
    else:
        raise ValueError(f"unknown method {method!r}")
    if trace.best_X is None:
        raise RuntimeError("budget too small: no configuration evaluated")
    return trace.best_X, trace, counter


__all__ = ["optimize", "LOCAL_METHODS", "GLOBAL_METHODS", "Counter", "math"]
