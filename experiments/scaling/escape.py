"""E9: escape from local optima at large N under equal wall-clock budgets.
Strategies (all blind, same global stage and polish):
  hop      patch hopping, k=30 nearest points, sigma = 0.5 theta (hypothesis H)
  hop_k100 patch hopping with k=100
  global   all points perturbed, sigma = 0.15 theta, same accept rule
  restart  independent restarts of the pipeline, keep the best
python experiments/scaling/escape.py --ns 128,256,512 --seeds 3 --time-per-n 128:60,256:120,512:240 --out F"""
import argparse, json, math, time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from tammes.known import best_known_deg
from tammes.objectives import Counter
from tammes.optimization.scalable import solve_any, patch_hopping, global_stage, polish
from tammes.initialization import make_init
from tammes.sparse import max_dot_sparse, lse_continuation_polish

def deg(f): return math.degrees(math.acos(max(-1, min(1, f))))

def task(args):
    n, seed, strat, T = args
    t0 = time.perf_counter()
    if strat == "restart":
        best, s, starts = None, seed * 1000, 0
        while time.perf_counter() - t0 < T or best is None:
            X, _ = solve_any(n, seed=s, hop=False); s += 1; starts += 1
            f = max_dot_sparse(X)
            if best is None or f < best[0]: best = (f, X)
        f = best[0]; extra = {"starts": starts}
    else:
        k = {"hop": 30, "hop_k100": 100, "global": n}[strat]
        sig = 0.15 if strat == "global" else 0.5
        rng = np.random.default_rng(seed)
        X = lse_continuation_polish(global_stage(make_init("random", n, rng), Counter()), Counter(), t_rel=(1e-2, 1e-3, 1e-5))
        f_first = max_dot_sparse(X)
        hist = []
        c = Counter(max_time=max(0.0, T - (time.perf_counter() - t0)))
        X = patch_hopping(X, c, rng, k=k, sigma_rel=sig, history=hist)
        X = polish(X, Counter())
        f = max_dot_sparse(X); extra = {"first_deg": deg(f_first), "hops": len(hist), "accepted": sum(g < ff for _, g, ff in hist)}
    return {"n": n, "seed": seed, "strategy": strat, "budget": T, "deg": deg(f), "best_known": best_known_deg(n),
            "time": time.perf_counter() - t0, **extra}

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--ns", default="128,256,512"); ap.add_argument("--seeds", type=int, default=3)
    ap.add_argument("--strategies", default="hop,hop_k100,global,restart")
    ap.add_argument("--time-per-n", default="128:60,256:120,512:240"); ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    T = {int(k): float(v) for k, v in (x.split(":") for x in a.time_per_n.split(","))}
    jobs = [(int(n), s, st, T[int(n)]) for n in a.ns.split(",") for s in range(a.seeds) for st in a.strategies.split(",")]
    with open(a.out, "w") as fh, ProcessPoolExecutor(a.workers) as ex:
        for r in ex.map(task, jobs):
            fh.write(json.dumps(r) + "\n"); fh.flush()
