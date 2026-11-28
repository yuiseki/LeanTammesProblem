"""Scaling probe of the neighbour-list pipeline: init -> sparse LSE -> sparse SLP.
Usage: python experiments/scaling/probe.py N [N ...] [--init random|fibonacci] [--t -0.02]
Prints one JSON line per N (blind; no known coordinates)."""
import argparse, json, math, time
import numpy as np
from tammes.initialization import make_init
from tammes.known import best_known_deg, fejes_toth_bound_deg
from tammes.objectives import Counter
from tammes.sparse import lse_sparse, max_dot_sparse, slp_polish_sparse

ap = argparse.ArgumentParser()
ap.add_argument("ns", type=int, nargs="+")
ap.add_argument("--init", default="random")
ap.add_argument("--t", type=float, default=-0.02)
ap.add_argument("--seed", type=int, default=0)
ap.add_argument("--polish-iter", type=int, default=400)
a = ap.parse_args()
deg = lambda f: math.degrees(math.acos(max(-1, min(1, f))))
for n in a.ns:
    rng = np.random.default_rng(a.seed)
    X = make_init(a.init, n, rng)
    c = Counter()
    t0 = time.perf_counter(); f0 = max_dot_sparse(X)
    X = lse_sparse(X, c, t=a.t); t1 = time.perf_counter(); f1 = max_dot_sparse(X)
    X = slp_polish_sparse(X, c, maxiter=a.polish_iter); t2 = time.perf_counter(); f2 = max_dot_sparse(X)
    bk = best_known_deg(n)
    print(json.dumps({"n": n, "init": a.init, "t": a.t, "seed": a.seed, "init_deg": deg(f0), "lse_deg": deg(f1),
                      "final_deg": deg(f2), "best_known": bk, "fejes_toth": fejes_toth_bound_deg(n),
                      "gap_deg": None if bk is None else bk - deg(f2), "ratio_ft": deg(f2) / fejes_toth_bound_deg(n),
                      "t_lse": t1 - t0, "t_polish": t2 - t1, **c.as_dict()}), flush=True)
