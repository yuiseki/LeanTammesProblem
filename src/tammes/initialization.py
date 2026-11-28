"""Seeded initial configurations for any N >= 2.

None of these reads a known optimal configuration.  ``symmetric_rings`` builds
a generic C_k-symmetric ring arrangement chosen from N alone (no table of
special N); ``add_point`` / ``delete_point`` build N from an N-1 / N+1
configuration supplied by the caller (cross-N transfer).
"""

from __future__ import annotations

import math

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


def _icosahedron() -> tuple[np.ndarray, np.ndarray]:
    """Vertices (12, 3) and faces (20, 3) of the regular icosahedron."""
    g = (1 + 5 ** 0.5) / 2
    V = np.array([[-1, g, 0], [1, g, 0], [-1, -g, 0], [1, -g, 0], [0, -1, g], [0, 1, g],
                  [0, -1, -g], [0, 1, -g], [g, 0, -1], [g, 0, 1], [-g, 0, -1], [-g, 0, 1]], float)
    V /= np.linalg.norm(V, axis=1, keepdims=True)
    F = np.array([[0, 11, 5], [0, 5, 1], [0, 1, 7], [0, 7, 10], [0, 10, 11], [1, 5, 9], [5, 11, 4],
                  [11, 10, 2], [10, 7, 6], [7, 1, 8], [3, 9, 4], [3, 4, 2], [3, 2, 6], [3, 6, 8],
                  [3, 8, 9], [4, 9, 5], [2, 4, 11], [6, 2, 10], [8, 6, 7], [9, 8, 1]])
    return V, F


def geodesic_grid(h: int, k: int = 0) -> np.ndarray:
    """Caspar--Klug geodesic grid with indices (h, k): every icosahedron face
    carries the triangular lattice whose face triangle has corners at the
    lattice vectors 0, B = h e1 + k e2 and rot60(B); lattice points inside
    (barycentric coordinates >= 0) are mapped to the spherical face and
    projected radially.  ``10 T + 2`` points with ``T = h^2 + h k + k^2``;
    exactly 12 have 5 neighbours, the rest 6.  (h, 0) is the class-I grid."""
    V, F = _icosahedron()
    e1 = np.array([1.0, 0.0])
    e2 = np.array([0.5, math.sqrt(3) / 2])
    B = h * e1 + k * e2
    c60, s60 = 0.5, math.sqrt(3) / 2
    C = np.array([c60 * B[0] - s60 * B[1], s60 * B[0] + c60 * B[1]])
    M = np.linalg.inv(np.column_stack([B, C]))
    r = h + k + 1
    ii, jj = np.meshgrid(np.arange(-r, 2 * r + 1), np.arange(-r, 2 * r + 1))
    L = np.outer(ii.ravel(), e1) + np.outer(jj.ravel(), e2)
    lam_bc = L @ M.T
    lam = np.column_stack([1 - lam_bc.sum(axis=1), lam_bc])
    lam = lam[np.all(lam >= -1e-9, axis=1)]
    pts = np.vstack([lam @ V[f] for f in F])
    P = normalize(pts)
    _, keep = np.unique(np.round(P, 9), axis=0, return_index=True)
    return P[np.sort(keep)]


def _grid_indices_for(n: int) -> tuple[int, int]:
    """Smallest T = h^2 + h k + k^2 (h >= k >= 0, h >= 1) with 10 T + 2 >= n."""
    best = None
    hmax = max(1, math.ceil(math.sqrt(max(n - 2, 0) / 10)) + 1)
    for h in range(1, hmax + 1):
        for k in range(0, h + 1):
            T = h * h + h * k + k * k
            if 10 * T + 2 >= n and (best is None or T < best[0]):
                best = (T, h, k)
    return best[1], best[2]


def icosahedral(n: int, rng: np.random.Generator) -> np.ndarray:
    """Hypothesis I (E12): a *single-crystal* start for any N.

    Random starts relax into polycrystals whose grain boundaries (chains of
    5-7 dislocations) cost angle at large N (E11, SVG of N = 16384).
    Topology only forces 12 disclinations; a geodesic grid has exactly
    those.  Take the Caspar--Klug grid with the smallest ``10 T + 2 >= n``,
    delete the surplus points uniformly at random (vacancies for the
    optimiser to relax), and rotate randomly.  Generic in N; no known
    configuration is used."""
    if n < 12:
        return uniform_random(n, rng)
    h, k = _grid_indices_for(n)
    P = geodesic_grid(h, k)
    if len(P) > n:
        P = P[np.sort(rng.choice(len(P), size=n, replace=False))]
    return normalize(P @ random_rotation(rng).T)


INITIALIZERS = {
    "icosahedral": icosahedral,
    "random": lambda n, rng: uniform_random(n, rng),
    "fibonacci": lambda n, rng: fibonacci(n, rng),
    "rings": lambda n, rng: symmetric_rings(n, rng),
}


def make_init(name: str, n: int, rng: np.random.Generator) -> np.ndarray:
    if name not in INITIALIZERS:
        raise ValueError(f"unknown init {name!r}; choose from {sorted(INITIALIZERS)}")
    return INITIALIZERS[name](n, rng)
