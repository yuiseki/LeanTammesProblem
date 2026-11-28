"""E12b: defect counts (Delaunay degree != 6) before/after optimisation, and SVGs.
python experiments/scaling/defects.py N SEED"""
import math, sys
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from tammes.initialization import make_init
from tammes.objectives import Counter
from tammes.sparse import lse_sparse, riesz_sparse, lse_continuation_polish, max_dot_sparse
from tammes.visualization import delaunay_degrees, render_svg

N, SEED = int(sys.argv[1]), int(sys.argv[2])

def run(args):
    init, riesz = args
    X0 = make_init(init, N, np.random.default_rng(SEED))
    d0 = delaunay_degrees(X0)
    X = riesz_sparse(X0, Counter(), s=3.0) if riesz else X0
    X = lse_continuation_polish(lse_sparse(X, Counter(), t=-0.02), Counter())
    d = delaunay_degrees(X)
    name = f"{init}{'_riesz' if riesz else ''}"
    with open(f"results/scratch/e12_{name}_{N}.svg", "w") as fh:
        fh.write(render_svg(X, title=name))
    return name, int((d0 != 6).sum()), {k: int((d == k).sum()) for k in (4, 5, 7, 8)}, math.degrees(math.acos(max_dot_sparse(X)))

if __name__ == "__main__":
    with ProcessPoolExecutor(3) as ex:
        for r in ex.map(run, [("icosahedral", False), ("icosahedral", True), ("random", True)]):
            print(r, flush=True)
