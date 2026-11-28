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
