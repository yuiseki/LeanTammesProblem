"""Benchmark runner: methods x N x seeds under an equal sweep budget."""

from __future__ import annotations

import json
import statistics
import time
from pathlib import Path

import numpy as np

from .known import best_known_deg
from .optimization import optimize
from .results import software

# default per-method parameters; every method runs until the shared sweep budget
DEFAULTS = {
    "lse": {"starts": 10**9},
    "rgd": {"starts": 10**9},
    "riesz": {"starts": 10**9},
    "slsqp": {"starts": 10**9},
    "multistart": {"starts": 10**9, "local": "lse"},
    "bh": {"hops": 10**9, "local": "lse"},
    "sa": {"steps": 10**9},
    "lse_cont": {"starts": 10**9},
    "riesz_cont": {"starts": 10**9},
    "lse_short": {"starts": 10**9},
    "bh_rr": {"local": "lse"},
    "bh_rr_random": {"local": "lse"},
    "bh_patch": {"local": "lse"},
    "bh_mixed": {"local": "lse"},
    "pop": {"local": "lse"},
    "lse_mix": {"starts": 10**9},
    "lse_t3e-3": {"starts": 10**9},
    "lse_t1e-2": {"starts": 10**9},
    "lse_t3e-2": {"starts": 10**9},
    "bh_mix": {"hops": 10**9},
    "solver_mix": {"starts": 10**9},
    "bh_solver_mix": {"hops": 10**9},
}


def success(theta_deg: float, best: float | None, tol: float = 1e-6) -> bool | None:
    return None if best is None else theta_deg >= best - tol


def run_one(n, method, seed, max_sweeps, params=None, max_time=None):
    kw = dict(DEFAULTS.get(method, {}))
    if method == "sa":
        # SA needs a finite schedule: spend ~90% of the budget annealing
        kw["steps"] = int(0.9 * max_sweeps * n)
    kw.update(params or {})
    t = time.perf_counter()
    X, trace, counter = optimize(n, method, seed=seed, max_sweeps=max_sweeps, max_time=max_time, **kw)
    dt = time.perf_counter() - t
    md = float(trace.best_f)
    deg = float(np.degrees(np.arccos(np.clip(md, -1.0, 1.0))))
    # sweeps needed to first reach the best-known value (within 1e-6 deg)
    best = best_known_deg(n)
    hit = hit_t = None
    if best is not None:
        for sw, f, el in trace.history:
            if np.degrees(np.arccos(np.clip(f, -1.0, 1.0))) >= best - 1e-6:
                hit, hit_t = sw, el
                break
    p_hit = None
    if best is not None and trace.local_optima:
        p_hit = float(np.mean([np.degrees(np.arccos(np.clip(f, -1.0, 1.0))) >= best - 1e-6 for f in trace.local_optima]))
    return {"n": n, "method": method, "seed": seed, "theta_deg": deg, "p_hit_local": p_hit, "max_dot": md, "time_s": dt,
            "counts": counter.as_dict(), "n_local": len(trace.local_optima), "sweeps_to_best": hit, "time_to_best": hit_t,
            "success": success(deg, best), "points": X.tolist()}


def aggregate(runs):
    by = {}
    for r in runs:
        by.setdefault((r["n"], r["method"]), []).append(r)
    rows = []
    for (n, m), rs in sorted(by.items()):
        th = [r["theta_deg"] for r in rs]
        best = best_known_deg(n)
        succ = [r["success"] for r in rs if r["success"] is not None]
        rows.append({"n": n, "method": m, "runs": len(rs), "best_deg": max(th), "median_deg": statistics.median(th),
                     "std_deg": statistics.pstdev(th), "best_known_deg": best,
                     "gap_best_deg": None if best is None else best - max(th),
                     "success_rate": None if not succ else sum(succ) / len(succ),
                     "mean_time_s": statistics.mean(r["time_s"] for r in rs),
                     "mean_sweeps": statistics.mean(r["counts"]["sweeps"] for r in rs),
                     "mean_p_hit_local": (statistics.mean([r["p_hit_local"] for r in rs if r.get("p_hit_local") is not None])
                                          if any(r.get("p_hit_local") is not None for r in rs) else None),
                     "median_time_to_best": (statistics.median([r["time_to_best"] for r in rs if r.get("time_to_best") is not None])
                                             if any(r.get("time_to_best") is not None for r in rs) else None),
                     "median_sweeps_to_best": (statistics.median([r["sweeps_to_best"] for r in rs if r["sweeps_to_best"] is not None])
                                               if any(r["sweeps_to_best"] is not None for r in rs) else None)})
    return rows


def markdown_table(rows) -> str:
    out = ["| N | method | runs | best (deg) | median | std | best known | gap | success | p_hit/local | sweeps→best (med) | time/run (s) |",
           "|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for r in rows:
        gap = "" if r["gap_best_deg"] is None else f"{r['gap_best_deg']:.2e}"
        sr = "" if r["success_rate"] is None else f"{r['success_rate']:.2f}"
        stb = "" if r["median_sweeps_to_best"] is None else f"{r['median_sweeps_to_best']:.0f}"
        ph = "" if r.get("mean_p_hit_local") is None else f"{r['mean_p_hit_local']:.3f}"
        bk = "" if r["best_known_deg"] is None else f"{r['best_known_deg']:.7f}"
        out.append(f"| {r['n']} | {r['method']} | {r['runs']} | {r['best_deg']:.7f} | {r['median_deg']:.7f} | "
                   f"{r['std_deg']:.2e} | {bk} | {gap} | {sr} | {ph} | {stb} | {r['mean_time_s']:.2f} |")
    return "\n".join(out)


def _task(args):
    return run_one(*args)


def run_benchmark(ns, methods, seeds, max_sweeps, out=None, params=None, quiet=False, workers: int = 1,
                  max_time: float | None = None):
    """Each (n, method, seed) run is independent and deterministic given its
    seed, so running them in a process pool does not change the numbers
    (only wall-clock times, which are measured per run)."""
    params = params or {}
    tasks = [(n, m, s, max_sweeps, params.get(m) if isinstance(params.get(m), dict) else None, max_time)
             for n in ns for m in methods for s in seeds]
    runs = []
    if workers > 1:
        from concurrent.futures import ProcessPoolExecutor

        with ProcessPoolExecutor(workers) as ex:
            it = ex.map(_task, tasks)
            for r in it:
                runs.append(r)
                if not quiet:
                    print(f"N={r['n']:4d} {r['method']:10s} seed={r['seed']} theta={r['theta_deg']:.8f} "
                          f"succ={r['success']} t={r['time_s']:.2f}s sweeps={r['counts']['sweeps']}", flush=True)
    else:
        for t in tasks:
            r = run_one(*t)
            runs.append(r)
            if not quiet:
                print(f"N={r['n']:4d} {r['method']:10s} seed={r['seed']} theta={r['theta_deg']:.8f} "
                      f"succ={r['success']} t={r['time_s']:.2f}s sweeps={r['counts']['sweeps']}", flush=True)
    rows = aggregate(runs)
    if not quiet:
        print(markdown_table(rows))
    if out:
        Path(out).parent.mkdir(parents=True, exist_ok=True)
        Path(out).write_text(json.dumps({"schema": "tammes-benchmark/1", "max_sweeps": max_sweeps,
                                         "methods": methods, "ns": list(ns), "seeds": list(seeds),
                                         "software": software(), "summary": rows, "runs": runs}) + "\n")
    return runs, rows
