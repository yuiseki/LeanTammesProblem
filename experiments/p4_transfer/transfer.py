"""Hypothesis C: cross-N transfer.

For each seed, three runs over N = lo..hi with the same per-N sweep budget:
  up    : N-1 best  -> add a point at the deepest hole -> local solve -> basin hopping
  down  : N+1 best  -> delete the best point to remove -> local solve -> basin hopping
  blind : basin hopping from a random start
The chains are blind as a whole (the first N of each chain starts at random).
Success = best known value reached within 1e-6 deg.

Usage: python experiments/p4_transfer/transfer.py --lo 13 --hi 32 --seeds 10 --sweeps 5000
"""

import argparse
import json
from concurrent.futures import ProcessPoolExecutor

import numpy as np

from tammes.initialization import add_point, delete_point
from tammes.known import best_known_deg
from tammes.objectives import BudgetExhausted, Counter, max_dot_counted
from tammes.optimization.global_search import SearchTrace, basin_hopping, local_solve


def solve_from(n, X0, rng, sweeps):
    c = Counter(max_sweeps=sweeps)
    tr = SearchTrace()
    try:
        if X0 is not None:
            X = local_solve(X0, c, "lse")
            tr.offer(X, max_dot_counted(X), c)
        basin_hopping(n, rng, c, hops=10**9, local="lse", X0=tr.best_X, trace=tr)
    except BudgetExhausted:
        pass
    return tr


def deg(f):
    return float(np.degrees(np.arccos(np.clip(f, -1, 1))))


def run(args):
    seed, lo, hi, sweeps = args
    out = {"seed": seed, "up": {}, "down": {}, "blind": {}, "first_local": {"up": {}, "down": {}}}
    rng = np.random.default_rng(seed)
    prev = None
    for n in range(lo, hi + 1):
        X0 = None if prev is None else add_point(prev, rng)
        tr = solve_from(n, X0, rng, sweeps)
        out["up"][n] = deg(tr.best_f)
        out["first_local"]["up"][n] = deg(tr.local_optima[0])
        prev = tr.best_X
    rng = np.random.default_rng(10_000 + seed)
    prev = None
    for n in range(hi + 1, lo - 1, -1):
        X0 = None if prev is None else delete_point(prev, rng)
        tr = solve_from(n, X0, rng, sweeps)
        if n <= hi:
            out["down"][n] = deg(tr.best_f)
            out["first_local"]["down"][n] = deg(tr.local_optima[0])
        prev = tr.best_X
    rng = np.random.default_rng(20_000 + seed)
    for n in range(lo, hi + 1):
        out["blind"][n] = deg(solve_from(n, None, rng, sweeps).best_f)
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--lo", type=int, default=13)
    ap.add_argument("--hi", type=int, default=32)
    ap.add_argument("--seeds", type=int, default=10)
    ap.add_argument("--sweeps", type=int, default=5000)
    ap.add_argument("--workers", type=int, default=10)
    ap.add_argument("--out", default="results/p4_transfer.json")
    a = ap.parse_args()
    with ProcessPoolExecutor(a.workers) as ex:
        res = list(ex.map(run, [(s, a.lo, a.hi, a.sweeps) for s in range(a.seeds)]))
    print("N   best_known     up  down blind   first-local-hit(up,down)")
    tot = {"up": 0, "down": 0, "blind": 0}
    for n in range(a.lo, a.hi + 1):
        b = best_known_deg(n)
        cnt = {k: sum(r[k][n] >= b - 1e-6 for r in res) for k in tot}
        fl = [sum(r["first_local"][k][n] >= b - 1e-6 for r in res) for k in ("up", "down")]
        for k in tot:
            tot[k] += cnt[k]
        print(f"{n:3d} {b:.7f} {cnt['up']:5d} {cnt['down']:5d} {cnt['blind']:5d}   {fl}")
    print("total", tot)
    json.dump({"args": vars(a), "runs": res}, open(a.out, "w"))
