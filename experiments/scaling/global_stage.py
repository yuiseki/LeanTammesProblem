"""E7: which global (basin-selecting) stage gives the best basins at large N?
Each variant: init -> surrogate stage -> lse_continuation_polish (same polish).
python experiments/scaling/global_stage.py --ns 128,256,512,1024 --seeds 4 --workers 4 --out FILE"""
import argparse, json, math, time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from tammes.initialization import make_init
from tammes.known import best_known_deg, fejes_toth_bound_deg
from tammes.objectives import Counter
from tammes.sparse import lse_sparse, riesz_sparse, lse_continuation_polish, max_dot_sparse

VARIANTS = {
    "lse.005": ("random", [("lse", -0.005)]),
    "lse.02": ("random", [("lse", -0.02)]),
    "lse.05": ("random", [("lse", -0.05)]),
    "lse.1": ("random", [("lse", -0.1)]),
    "riesz6>lse.02": ("random", [("riesz", 6.0), ("lse", -0.02)]),
    "riesz12>lse.02": ("random", [("riesz", 12.0), ("lse", -0.02)]),
    "riesz3>lse.02": ("random", [("riesz", 3.0), ("lse", -0.02)]),
    "fib>lse.02": ("fibonacci", [("lse", -0.02)]),
    "ico>lse.02": ("icosahedral", [("lse", -0.02)]),
    "ico>riesz3>lse.02": ("icosahedral", [("riesz", 3.0), ("lse", -0.02)]),
    "riesz3>lse.05": ("random", [("riesz", 3.0), ("lse", -0.05)]),
    "fib>riesz3>lse.02": ("fibonacci", [("riesz", 3.0), ("lse", -0.02)]),
}

def deg(f): return math.degrees(math.acos(max(-1, min(1, f))))

def task(args):
    n, seed, name = args
    init, stages = VARIANTS[name]
    c = Counter(); t = time.perf_counter()
    X = make_init(init, n, np.random.default_rng(seed))
    for kind, p in stages:
        X = lse_sparse(X, c, t=p) if kind == "lse" else riesz_sparse(X, c, s=p)
    t_stage = time.perf_counter() - t; f_stage = max_dot_sparse(X)
    X = lse_continuation_polish(X, c)
    return {"n": n, "seed": seed, "variant": name, "stage_deg": deg(f_stage), "deg": deg(max_dot_sparse(X)),
            "best_known": best_known_deg(n), "fejes_toth": fejes_toth_bound_deg(n), "t_stage": t_stage,
            "time": time.perf_counter() - t, **c.as_dict()}

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--ns", default="128,256,512,1024"); ap.add_argument("--seeds", type=int, default=4); ap.add_argument("--seed-start", type=int, default=0)
    ap.add_argument("--variants", default=",".join(VARIANTS)); ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    jobs = [(int(n), s, v) for n in a.ns.split(",") for s in range(a.seed_start, a.seed_start + a.seeds) for v in a.variants.split(",")]
    jobs.sort(key=lambda j: -j[0])
    with open(a.out, "w") as fh, ProcessPoolExecutor(a.workers) as ex:
        for r in ex.map(task, jobs):
            fh.write(json.dumps(r) + "\n"); fh.flush()
