"""E6b: compare polishers from the same sparse-LSE output (blind, random init).
python experiments/scaling/polishers.py N [N ...] --seeds 3"""
import argparse, json, math, time
import numpy as np
from tammes.initialization import make_init
from tammes.known import best_known_deg
from tammes.objectives import Counter
from tammes.sparse import (lse_sparse, max_dot_sparse, slp_polish_sparse, lse_continuation_polish,
                           feasibility_search)
ap = argparse.ArgumentParser(); ap.add_argument("ns", type=int, nargs="+"); ap.add_argument("--seeds", type=int, default=3)
ap.add_argument("--which", default="slp,lsecont,feas,lsecont+slp,feas+slp")
a = ap.parse_args()
deg = lambda f: math.degrees(math.acos(max(-1, min(1, f))))
P = {"slp": lambda X, c: slp_polish_sparse(X, c), "lsecont": lse_continuation_polish, "feas": feasibility_search,
     "lsecont+slp": lambda X, c: slp_polish_sparse(lse_continuation_polish(X, c), c),
     "feas+slp": lambda X, c: slp_polish_sparse(feasibility_search(X, c), c)}
for n in a.ns:
    for seed in range(a.seeds):
        X0 = lse_sparse(make_init("random", n, np.random.default_rng(seed)), Counter(), t=-0.02)
        for name in a.which.split(","):
            c = Counter(); t = time.perf_counter(); X = P[name](X0, c); dt = time.perf_counter() - t
            print(json.dumps({"n": n, "seed": seed, "polish": name, "start_deg": deg(max_dot_sparse(X0)),
                              "deg": deg(max_dot_sparse(X)), "best_known": best_known_deg(n), "time": dt, **c.as_dict()}), flush=True)
