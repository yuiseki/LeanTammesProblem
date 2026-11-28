"""P5: census of local optima at N = 18 from blind multistart.

Each start: random init -> local solver -> SLP polish.  Local optima are
grouped by the O(3)/permutation-invariant signature (sorted inner products,
rounded to 7 decimals).  Output: JSON with each distinct optimum's angle,
count, contact count, rattlers and one representative configuration.

Usage: python experiments/p5_n18/census.py --starts 2000 --local lse --seed 0
"""

import argparse
import json
import time
from pathlib import Path

import numpy as np

from tammes.geometry import contact_graph, degrees, distance_signature, max_dot, rattlers
from tammes.initialization import make_init
from tammes.objectives import Counter
from tammes.optimization import LOCAL_METHODS  # noqa: F401  (registers research locals)
from tammes.optimization.global_search import local_solve

ap = argparse.ArgumentParser()
ap.add_argument("--n", type=int, default=18)
ap.add_argument("--starts", type=int, default=2000)
ap.add_argument("--local", default="lse")
ap.add_argument("--init", default="random")
ap.add_argument("--seed", type=int, default=0)
ap.add_argument("--out", default=None)
a = ap.parse_args()

rng = np.random.default_rng(a.seed)
c = Counter()
groups = {}
t0 = time.perf_counter()
for k in range(a.starts):
    X = local_solve(make_init(a.init, a.n, rng), c, a.local)
    sig = distance_signature(X, 7)
    md = max_dot(X)
    g = groups.get(sig)
    if g is None:
        e = contact_graph(X, 1e-8)
        groups[sig] = g = {"max_dot": md, "theta_deg": float(np.degrees(np.arccos(md))), "count": 0,
                           "contacts": len(e), "degree_sequence": sorted(degrees(e, a.n).tolist(), reverse=True),
                           "rattlers": rattlers(X, 1e-8), "first_start": k, "points": X.tolist()}
    g["count"] += 1
dt = time.perf_counter() - t0
res = sorted(groups.values(), key=lambda g: g["max_dot"])
out = {"n": a.n, "starts": a.starts, "local": a.local, "init": a.init, "seed": a.seed, "time_s": dt,
       "counts": c.as_dict(), "distinct": len(res), "optima": res}
path = Path(a.out or f"results/p5_census_n{a.n}_{a.local}_{a.init}_s{a.seed}.json")
path.write_text(json.dumps(out) + "\n")
print(f"N={a.n} starts={a.starts} distinct={len(res)} time={dt:.1f}s sweeps={c.sweeps}")
for g in res[:15]:
    print(f"  theta={g['theta_deg']:.10f} count={g['count']:5d} contacts={g['contacts']} rattlers={g['rattlers']}")
