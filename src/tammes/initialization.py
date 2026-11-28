"""Seeded initial configurations for any N >= 2.

None of these reads a known optimal configuration.  ``symmetric_rings`` builds
a generic C_k-symmetric ring arrangement chosen from N alone (no table of
special N); ``add_point`` / ``delete_point`` build N from an N-1 / N+1
configuration supplied by the caller (cross-N transfer).
"""

from __future__ import annotations

import numpy as np

from .geometry import normalize, random_rotation


def uniform_random(n: int, rng: np.random.Generator) -> np.ndarray:
    """Haar-uniform points on S^2 (normalised Gaussians)."""
    while True:
        X = rng.standard_normal((n, 3))
        if np.all(np.linalg.norm(X, axis=1) > 1e-12):
            return normalize(X)


def fibonacci(n: int, rng: np.random.Generator | None = None) -> np.ndarray:
    """Golden-angle spiral; randomly rotated when ``rng`` is given."""
    k = np.arange(n) + 0.5
    z = 1.0 - 2.0 * k / n
    r = np.sqrt(np.maximum(0.0, 1.0 - z * z))
    phi = np.pi * (3.0 - np.sqrt(5.0)) * k
    X = np.stack([r * np.cos(phi), r * np.sin(phi), z], axis=1)
    if rng is not None:
        X = X @ random_rotation(rng).T
    return normalize(X)


def symmetric_rings(n: int, rng: np.random.Generator, k: int | None = None) -> np.ndarray:
    """Generic C_k ring construction.

    Write ``n = m k + p`` with ``p`` in {0, 1, 2} pole points; place ``m`` rings of
    ``k`` points at latitudes spaced so the rings split the sphere's area evenly,
    twisting alternate rings by ``pi/k``.  ``k`` is drawn at random among the
    admissible values when not given.  Small random jitter breaks exact
    symmetry so optimisers can leave the symmetric subspace.
    """
    if n <= 3:
        return uniform_random(n, rng)
    if k is None:
        choices = [kk for kk in range(2, max(3, n // 2) + 1) if (n - (n % kk)) // kk >= 1 and n % kk <= 2]
        k = int(rng.choice(choices)) if choices else 3
    p = n % k
    m = (n - p) // k
    pts = []
    if p >= 1:
        pts.append([0.0, 0.0, 1.0])
    if p == 2:
        pts.append([0.0, 0.0, -1.0])
    # rings at polar angles evenly spaced strictly between the poles
    zs = np.cos(np.linspace(0.0, np.pi, m + 2)[1:-1])
    for r_i, z in enumerate(zs):
        rr = np.sqrt(max(0.0, 1 - z * z))
        off = (np.pi / k) * (r_i % 2)
        for a in range(k):
            ang = 2 * np.pi * a / k + off
            pts.append([rr * np.cos(ang), rr * np.sin(ang), z])
    X = np.array(pts[:n], dtype=float)
    while len(X) < n:  # only when explicit k gives a remainder > 2
        X = np.vstack([X, uniform_random(1, rng)])
    X = X + 1e-3 * rng.standard_normal(X.shape)
    return normalize(X @ random_rotation(rng).T)


def deepest_hole(X: np.ndarray, rng: np.random.Generator, samples: int = 20000) -> np.ndarray:
    """Approximate the point of S^2 farthest from the configuration (largest
    empty cap) by sampling and a few projected ascent steps."""
    C = uniform_random(samples, rng)
    score = (C @ X.T).max(axis=1)
    y = C[np.argmin(score)]
    for _ in range(200):  # subgradient refinement of min_y max_i <x_i, y>
        d = X @ y
        i = int(np.argmax(d))
        y = normalize((y - 0.01 * X[i])[None, :])[0]
    return y


def add_point(X_prev: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    """N from an (N-1)-configuration: insert a point at the deepest hole."""
    return np.vstack([X_prev, deepest_hole(X_prev, rng)])


def delete_point(X_next: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    """N from an (N+1)-configuration: remove the point whose removal leaves the
    smallest maximum inner product (ties broken by ``rng``)."""
    n1 = len(X_next)
    G = X_next @ X_next.T
    np.fill_diagonal(G, -np.inf)
    best, cand = np.inf, []
    for k in range(n1):
        keep = np.r_[0:k, k + 1:n1]
        m = G[np.ix_(keep, keep)].max()
        if m < best - 1e-14:
            best, cand = m, [k]
        elif abs(m - best) <= 1e-14:
            cand.append(k)
    k = int(rng.choice(cand))
    return np.delete(X_next, k, axis=0)


INITIALIZERS = {
    "random": lambda n, rng: uniform_random(n, rng),
    "fibonacci": lambda n, rng: fibonacci(n, rng),
    "rings": lambda n, rng: symmetric_rings(n, rng),
}


def make_init(name: str, n: int, rng: np.random.Generator) -> np.ndarray:
    if name not in INITIALIZERS:
        raise ValueError(f"unknown init {name!r}; choose from {sorted(INITIALIZERS)}")
    return INITIALIZERS[name](n, rng)
