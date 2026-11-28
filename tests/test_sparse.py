import numpy as np
import pytest

from tammes.geometry import max_dot
from tammes.initialization import fibonacci, uniform_random
from tammes.known import best_known_dot
from tammes.objectives import Counter, check_gradient, lse_value_grad
from tammes.optimization.local import lse_lbfgs
from tammes.sparse import (
    lse_value_grad_sparse,
    max_dot_sparse,
    overlap_value_grad,
    pairs_above,
    slp_polish_sparse,
)


@pytest.mark.parametrize("n", [2, 3, 7, 50, 400])
def test_max_dot_sparse_matches_dense(n):
    X = uniform_random(n, np.random.default_rng(n))
    assert max_dot_sparse(X) == pytest.approx(max_dot(X), abs=1e-14)


def test_pairs_above_matches_bruteforce():
    X = uniform_random(200, np.random.default_rng(1))
    c = 0.95
    i, j, d = pairs_above(X, c)
    G = X @ X.T
    iu, ju = np.triu_indices(200, 1)
    want = {(a, b) for a, b in zip(iu, ju) if G[a, b] >= c}
    assert set(zip(i.tolist(), j.tolist())) == want
    assert np.allclose(d, G[i, j])


def test_lse_sparse_matches_dense_at_small_t():
    X = uniform_random(60, np.random.default_rng(2))
    t = 1e-3
    f1, g1 = lse_value_grad(X, t)
    f2, g2 = lse_value_grad_sparse(X, t)
    assert f2 == pytest.approx(f1, abs=1e-12)
    assert np.max(np.abs(g1 - g2)) < 1e-10


def test_sparse_gradients():
    X = uniform_random(30, np.random.default_rng(3))
    assert check_gradient(lambda Y: lse_value_grad_sparse(Y, 5e-2), X) < 1e-6
    c = max_dot(X) - 0.05
    assert check_gradient(lambda Y: overlap_value_grad(Y, c), X) < 1e-6


def test_overlap_zero_iff_feasible():
    X = fibonacci(40)
    f = max_dot(X)
    assert overlap_value_grad(X, f + 1e-9)[0] == 0.0
    assert overlap_value_grad(X, f - 1e-3)[0] > 0.0


def test_sparse_polish_reaches_n18_record_from_lse():
    rng = np.random.default_rng(1)
    X = lse_lbfgs(uniform_random(18, rng), Counter())
    Y = slp_polish_sparse(X, Counter())
    assert max_dot(Y) <= max_dot(X)
    assert max_dot(Y) == pytest.approx(best_known_dot(18), abs=1e-10)


def test_riesz_sparse_gradient():
    from tammes.sparse import riesz_value_grad_sparse
    from tammes.geometry import normalize
    X = normalize(fibonacci(40) + 0.05 * np.random.default_rng(0).standard_normal((40, 3)))
    gmax = np.abs(riesz_value_grad_sparse(X, 6.0, 0.8)[1]).max()
    assert check_gradient(lambda Y: riesz_value_grad_sparse(Y, 6.0, 0.8), X, eps=1e-7) < 1e-7 * gmax


def test_lse_continuation_polish_never_worse():
    from tammes.sparse import lse_continuation_polish, feasibility_search
    X = fibonacci(80)
    for P in (lse_continuation_polish, feasibility_search):
        Y = P(X, Counter())
        assert max_dot(Y) <= max_dot(X) + 1e-15
