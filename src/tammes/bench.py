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
}


def success(theta_deg: float, best: float | None, tol: float = 1e-6) -> bool | None:
    return None if best is None else theta_deg >= best - tol


def run_one(n, method, seed, max_sweeps, params=None):
    kw = dict(DEFAULTS.get(method, {}))
    if method == "sa":
        # SA needs a finite schedule: spend ~90% of the budget annealing
        kw["steps"] = int(0.9 * max_sweeps * n)
    kw.update(params or {})
    t = time.perf_counter()
    X, trace, counter = optimize(n, method, seed=seed, max_sweeps=max_sweeps, **kw)
    dt = time.perf_counter() - t
    md = float(trace.best_f)
    deg = float(np.degrees(np.arccos(min(1.0, md))))
    # sweeps needed to first reach the best-known value (within 1e-6 deg)
    best = best_known_deg(n)
    hit = None
    if best is not None:
        for sw, f in trace.history:
            if np.degrees(np.arccos(min(1.0, f))) >= best - 1e-6:
                hit = sw
                break
    return {"n": n, "method": method, "seed": seed, "theta_deg": deg, "max_dot": md, "time_s": dt,
            "counts": counter.as_dict(), "n_local": len(trace.local_optima), "sweeps_to_best": hit,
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
                     "median_sweeps_to_best": (statistics.median([r["sweeps_to_best"] for r in rs if r["sweeps_to_best"] is not None])
                                               if any(r["sweeps_to_best"] is not None for r in rs) else None)})
    return rows


def markdown_table(rows) -> str:
    out = ["| N | method | runs | best (deg) | median | std | best known | gap | success | sweeps→best (med) | time/run (s) |",
           "|---|---|---|---|---|---|---|---|---|---|---|"]
    for r in rows:
        gap = "" if r["gap_best_deg"] is None else f"{r['gap_best_deg']:.2e}"
        sr = "" if r["success_rate"] is None else f"{r['success_rate']:.2f}"
        stb = "" if r["median_sweeps_to_best"] is None else f"{r['median_sweeps_to_best']:.0f}"
        bk = "" if r["best_known_deg"] is None else f"{r['best_known_deg']:.7f}"
        out.append(f"| {r['n']} | {r['method']} | {r['runs']} | {r['best_deg']:.7f} | {r['median_deg']:.7f} | "
                   f"{r['std_deg']:.2e} | {bk} | {gap} | {sr} | {stb} | {r['mean_time_s']:.2f} |")
    return "\n".join(out)


def run_benchmark(ns, methods, seeds, max_sweeps, out=None, params=None, quiet=False):
    runs = []
    for n in ns:
        for m in methods:
            for s in seeds:
                r = run_one(n, m, s, max_sweeps, (params or {}).get(m) if isinstance((params or {}).get(m), dict) else None)
                runs.append(r)
                if not quiet:
                    print(f"N={n:4d} {m:10s} seed={s} theta={r['theta_deg']:.8f} succ={r['success']} "
                          f"t={r['time_s']:.2f}s sweeps={r['counts']['sweeps']}", flush=True)
    rows = aggregate(runs)
    if not quiet:
        print(markdown_table(rows))
    if out:
        Path(out).parent.mkdir(parents=True, exist_ok=True)
        Path(out).write_text(json.dumps({"schema": "tammes-benchmark/1", "max_sweeps": max_sweeps,
                                         "methods": methods, "ns": list(ns), "seeds": list(seeds),
                                         "software": software(), "summary": rows, "runs": runs}) + "\n")
    return runs, rows
