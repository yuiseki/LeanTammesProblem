import math

import numpy as np
import pytest

from tammes.geometry import max_dot
from tammes.initialization import uniform_random
from tammes.objectives import (BudgetExhausted, Counter, check_gradient, lse_value_grad,
                               riesz_log_energy_value_grad)


def test_lse_gradient_and_bounds():
    X = uniform_random(9, np.random.default_rng(3))
    t = 0.02
    assert check_gradient(lambda Y: lse_value_grad(Y, t), X) < 1e-7
    f, _ = lse_value_grad(X, t)
    m = max_dot(X)
    assert m <= f <= m + t * math.log(9 * 8 / 2) + 1e-12


def test_riesz_gradient():
    X = uniform_random(8, np.random.default_rng(4))
    for s in (1.0, 6.0, 40.0):
        assert check_gradient(lambda Y: riesz_log_energy_value_grad(Y, s), X, eps=1e-7) < 1e-5


def test_riesz_large_s_no_overflow():
    X = uniform_random(30, np.random.default_rng(5))
    v, g = riesz_log_energy_value_grad(X, 2000.0)
    assert np.isfinite(v) and np.all(np.isfinite(g))


def test_counter_budget():
    c = Counter(max_sweeps=3)
    X = uniform_random(5, np.random.default_rng(0))
    for _ in range(3):
        lse_value_grad(X, 0.1, c)
    with pytest.raises(BudgetExhausted):
        lse_value_grad(X, 0.1, c)
