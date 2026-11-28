import math

import numpy as np
import pytest

from tammes.geometry import (contact_graph, distance_signature, max_dot, min_angle_deg, normalize,
                             random_rotation, rattlers)
from tammes.initialization import add_point, delete_point, fibonacci, make_init, symmetric_rings, uniform_random

OCTA = np.array([[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]], float)


def test_octahedron():
    assert max_dot(OCTA) == pytest.approx(0.0, abs=1e-15)
    assert min_angle_deg(OCTA) == pytest.approx(90.0)
    assert len(contact_graph(OCTA)) == 12


def test_tetrahedron():
    T = normalize(np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], float))
    assert max_dot(T) == pytest.approx(-1 / 3)


def test_rotation_invariance():
    rng = np.random.default_rng(1)
    X = uniform_random(15, rng)
    Q = random_rotation(rng)
    assert np.allclose(Q @ Q.T, np.eye(3)) and np.linalg.det(Q) == pytest.approx(1)
    assert max_dot(X @ Q.T) == pytest.approx(max_dot(X), abs=1e-14)
    perm = rng.permutation(15)
    assert distance_signature(X) == distance_signature((X @ Q.T)[perm])


@pytest.mark.parametrize("name", ["random", "fibonacci", "rings"])
@pytest.mark.parametrize("n", [2, 3, 5, 13, 18, 64])
def test_inits_on_sphere_and_seeded(name, n):
    X = make_init(name, n, np.random.default_rng(7))
    Y = make_init(name, n, np.random.default_rng(7))
    assert X.shape == (n, 3)
    assert np.allclose(np.linalg.norm(X, axis=1), 1)
    assert np.array_equal(X, Y)


def test_add_delete_point():
    rng = np.random.default_rng(0)
    X = fibonacci(11)
    assert add_point(X, rng).shape == (12, 3)
    assert delete_point(X, rng).shape == (10, 3)
    # deleting from the octahedron gives a square pyramid with max dot 0
    assert max_dot(delete_point(OCTA, rng)) == pytest.approx(0.0, abs=1e-15)


def test_rattlers_square_pyramid_plus():
    X = np.vstack([OCTA, normalize(np.array([[1, 1, 1.0]]))])
    # adding a point in a hole creates contacts; check the API works
    assert isinstance(rattlers(X), list)


def test_symmetric_rings_counts():
    for n in range(4, 40):
        X = symmetric_rings(n, np.random.default_rng(n))
        assert len(X) == n
