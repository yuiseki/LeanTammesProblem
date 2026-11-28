"""Basic geometry on the unit sphere S^2 in R^3.

All configurations are ``(n, 3)`` float64 arrays.  Functions here never
optimise anything; they are the ground truth used to evaluate every method.
"""

from __future__ import annotations

import numpy as np


def normalize(X: np.ndarray) -> np.ndarray:
    """Project each row onto the unit sphere (rows must be nonzero)."""
    X = np.asarray(X, dtype=float)
    norms = np.linalg.norm(X, axis=1, keepdims=True)
    if np.any(norms == 0):
        raise ValueError("cannot normalise a zero vector")
    return X / norms


def gram(X: np.ndarray) -> np.ndarray:
    return X @ X.T


def pair_indices(n: int) -> tuple[np.ndarray, np.ndarray]:
    return np.triu_indices(n, k=1)


def pairwise_dots(X: np.ndarray) -> np.ndarray:
    """All ``n(n-1)/2`` inner products ``<x_i, x_j>`` for ``i < j``."""
    i, j = pair_indices(len(X))
    return np.einsum("ij,ij->i", X[i], X[j])


def max_dot(X: np.ndarray) -> float:
    """``max_{i<j} <x_i, x_j>`` over all pairs (rows are normalised first)."""
    X = normalize(X)
    n = len(X)
    if n < 2:
        raise ValueError("need at least two points")
    G = gram(X)
    np.fill_diagonal(G, -np.inf)
    return float(G.max())


def min_angle(X: np.ndarray) -> float:
    """Minimum pairwise angle in radians, ``acos(max_dot)``."""
    return float(np.arccos(np.clip(max_dot(X), -1.0, 1.0)))


def min_angle_deg(X: np.ndarray) -> float:
    return float(np.degrees(min_angle(X)))


def dot_to_deg(d: float) -> float:
    return float(np.degrees(np.arccos(np.clip(d, -1.0, 1.0))))


def deg_to_dot(deg: float) -> float:
    return float(np.cos(np.radians(deg)))


def random_rotation(rng: np.random.Generator) -> np.ndarray:
    """Haar-random rotation matrix in SO(3) (QR of a Gaussian matrix)."""
    A = rng.standard_normal((3, 3))
    Q, R = np.linalg.qr(A)
    Q = Q * np.sign(np.diag(R))
    if np.linalg.det(Q) < 0:
        Q[:, 0] = -Q[:, 0]
    return Q


def tangent_project(X: np.ndarray, G: np.ndarray) -> np.ndarray:
    """Project ambient vectors ``G`` onto the tangent spaces at the rows of ``X``."""
    return G - np.sum(G * X, axis=1, keepdims=True) * X


def contact_graph(X: np.ndarray, tol: float = 1e-8) -> list[tuple[int, int]]:
    """Pairs whose inner product is within ``tol`` of the maximum (the contacts)."""
    X = normalize(X)
    m = max_dot(X)
    i, j = pair_indices(len(X))
    d = np.einsum("ij,ij->i", X[i], X[j])
    sel = d >= m - tol
    return list(zip(i[sel].tolist(), j[sel].tolist()))


def degrees(edges: list[tuple[int, int]], n: int) -> np.ndarray:
    deg = np.zeros(n, dtype=int)
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    return deg


def rattlers(X: np.ndarray, tol: float = 1e-8) -> list[int]:
    """Points with no contact at tolerance ``tol`` (free to move)."""
    deg = degrees(contact_graph(X, tol), len(X))
    return [int(k) for k in np.flatnonzero(deg == 0)]


def distance_signature(X: np.ndarray, decimals: int = 6) -> tuple:
    """Rotation-, reflection- and permutation-invariant fingerprint.

    The sorted multiset of pairwise inner products.  Equal configurations up to
    O(3) and relabelling have equal signatures; the converse is not guaranteed
    but is a good practical test for "same local optimum".
    """
    return tuple(np.round(np.sort(pairwise_dots(normalize(X))), decimals).tolist())
