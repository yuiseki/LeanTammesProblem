import math

import numpy as np
import pytest

from tammes.geometry import max_dot
from tammes.optimization.scalable import patch_perturb, solve_any


@pytest.mark.parametrize("n", [2, 3, 4, 6])
def test_solve_any_tiny(n):
    X, _ = solve_any(n, seed=0, hop=False)
    assert X.shape == (n, 3)
    assert np.allclose(np.linalg.norm(X, axis=1), 1)
    want = {2: -1.0, 3: -0.5, 4: -1 / 3, 6: 0.0}[n]  # compare cosines: acos is ill-conditioned at -1
    assert max_dot(X) == pytest.approx(want, abs=1e-9)


def test_solve_any_hop_not_worse_than_stage():
    X, info = solve_any(60, seed=1, max_time=4.0)
    assert math.degrees(math.acos(max_dot(X))) >= info["stage_deg"] - 1e-9
    assert info["hops"] >= 1


def test_patch_perturb_moves_only_k_points():
    rng = np.random.default_rng(0)
    X = np.random.default_rng(1).standard_normal((100, 3))
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    Y = patch_perturb(X, rng, k=10, sigma=0.1)
    assert int(np.sum(np.any(np.abs(Y - X) > 1e-12, axis=1))) == 10


def test_cli_solve_writes_json_and_svg(tmp_path):
    import json
    from tammes.cli import main
    out = tmp_path / "s.json"
    with pytest.raises(SystemExit) as e:
        main(["solve", "--n", "40", "--out", str(out)])
    assert e.value.code == 0
    d = json.loads(out.read_text())
    assert d["n"] == 40 and len(d["points"]) == 40 and d["provenance"] == "blind"
    assert 0.9 < d["ratio_to_fejes_toth"] < 1.0
    assert out.with_suffix(".svg").read_text().startswith("<svg")


@pytest.mark.parametrize("hk", [(1, 0), (1, 1), (2, 1), (4, 0), (3, 2)])
def test_geodesic_grid_counts_and_12_disclinations(hk):
    from tammes.initialization import geodesic_grid
    from tammes.visualization import delaunay_degrees
    h, k = hk
    P = geodesic_grid(h, k)
    assert len(P) == 10 * (h * h + h * k + k * k) + 2
    d = delaunay_degrees(P)
    assert int(np.sum(d == 5)) == 12 and int(np.sum((d != 5) & (d != 6))) == 0


@pytest.mark.parametrize("n", [5, 13, 100, 1000])
def test_icosahedral_init_any_n(n):
    from tammes.initialization import make_init
    X = make_init("icosahedral", n, np.random.default_rng(0))
    assert X.shape == (n, 3) and np.allclose(np.linalg.norm(X, axis=1), 1)
