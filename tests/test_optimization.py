import numpy as np
import pytest

from tammes.geometry import min_angle_deg
from tammes.known import BEST_KNOWN_DEG, fejes_toth_bound_deg
from tammes.objectives import Counter
from tammes.optimization import optimize
from tammes.optimization.local import LOCAL_METHODS, slp_polish
from tammes.initialization import uniform_random


@pytest.mark.parametrize("n", [3, 4, 5, 6, 12, 24])
def test_reproduce_known_optima_blind(n):
    X, trace, _ = optimize(n, "multistart", seed=0, starts=10)
    assert min_angle_deg(X) == pytest.approx(BEST_KNOWN_DEG[n], abs=1e-6)


@pytest.mark.parametrize("method", list(LOCAL_METHODS))
def test_local_methods_improve_random_start(method):
    X0 = uniform_random(14, np.random.default_rng(2))
    X = LOCAL_METHODS[method](X0, Counter())
    assert np.allclose(np.linalg.norm(X, axis=1), 1)
    assert min_angle_deg(X) > min_angle_deg(X0)


def test_never_exceeds_upper_bound():
    for n in (7, 13, 18):
        X, *_ = optimize(n, "bh", seed=1, hops=5)
        assert min_angle_deg(X) <= fejes_toth_bound_deg(n) + 1e-9


def test_determinism():
    a, *_ = optimize(13, "bh", seed=5, hops=3)
    b, *_ = optimize(13, "bh", seed=5, hops=3)
    assert np.array_equal(a, b)


def test_budget_respected():
    _, _, c = optimize(16, "bh", seed=0, hops=10**6, max_sweeps=300)
    assert c.sweeps <= 300 + 2


def test_sa_runs():
    X, *_ = optimize(8, "sa", seed=0, steps=20000)
    assert min_angle_deg(X) > 70


@pytest.mark.parametrize("method", ["lse_cont", "riesz_cont", "lse_short", "bh_rr", "bh_patch", "bh_mixed", "pop", "lse_mix", "bh_mix", "solver_mix", "bh_solver_mix"])
def test_research_methods_run(method):
    X, trace, c = optimize(13, method, seed=0, max_sweeps=3000)
    assert np.allclose(np.linalg.norm(X, axis=1), 1)
    assert min_angle_deg(X) > 55.0
