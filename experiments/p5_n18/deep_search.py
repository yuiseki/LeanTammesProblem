"""P5: concentrated blind search at N = 18 with several strategies.

For each (method, seed) the run's best configuration and every polished local
optimum value are recorded.  Any configuration whose all-pairs max_dot is
below the record's cosine (an apparent improvement) is saved separately and
must then pass the exact certificate check (docs/CERTIFICATION.md section 5).

Usage: python experiments/p5_n18/deep_search.py --sweeps 200000 --seeds 4 --workers 12
"""

import argparse
import json
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

from tammes.known import BEST_KNOWN_COS
from tammes.optimization import optimize

STRATEGIES = {
    "bh": {"local": "lse"},
    "bh_mixed": {"local": "lse"},
    "bh_rr": {"local": "lse"},
    "pop": {"local": "lse"},
    "lse_cont": {"starts": 10**9},
    "riesz_cont": {"starts": 10**9},
    "multistart_rings": {"starts": 10**9, "init": "rings"},
    "multistart_fib": {"starts": 10**9, "init": "fibonacci"},
    "slsqp": {"starts": 10**9},
}


def run(args):
    name, seed, sweeps, n = args
    kw = dict(STRATEGIES[name])
    method = "multistart" if name.startswith("multistart") else name
    t = time.perf_counter()
    X, tr, c = optimize(n, method, seed=1000 + seed, max_sweeps=sweeps, **kw)
    return {"strategy": name, "seed": seed, "best_max_dot": tr.best_f, "time_s": time.perf_counter() - t,
            "sweeps": c.sweeps, "n_local": len(tr.local_optima),
            "local_optima": sorted(set(round(f, 10) for f in tr.local_optima))[:50],
            "points": X.tolist()}


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=18)
    ap.add_argument("--sweeps", type=int, default=200000)
    ap.add_argument("--seeds", type=int, default=4)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--strategies", default=",".join(STRATEGIES))
    ap.add_argument("--out", default="results/p5_deep_n18.json")
    a = ap.parse_args()
    rec = BEST_KNOWN_COS[a.n]
    tasks = [(s, k, a.sweeps, a.n) for s in a.strategies.split(",") for k in range(a.seeds)]
    with ProcessPoolExecutor(a.workers) as ex:
        res = list(ex.map(run, tasks))
    for r in res:
        r["below_record_cos"] = r["best_max_dot"] < rec - 1e-12
        print(f"{r['strategy']:16s} seed={r['seed']} best_cos={r['best_max_dot']:.15f} "
              f"theta={np.degrees(np.arccos(r['best_max_dot'])):.10f} locals={r['n_local']} t={r['time_s']:.0f}s "
              f"{'APPARENT IMPROVEMENT' if r['below_record_cos'] else ''}")
    Path(a.out).write_text(json.dumps({"n": a.n, "record_cos": rec, "sweeps_per_run": a.sweeps, "runs": res}) + "\n")
