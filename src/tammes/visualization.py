"""Deterministic renders computed from the real coordinates.

Each point gets a spherical cap of angular radius ``theta/2`` (``theta`` the
configuration's minimum angle), so touching caps mark contacts.  Two
orthographic views (looking down +z and -z) are drawn side by side.
Caps are coloured by the point's degree in the spherical Delaunay
triangulation (convex hull): 5 (pentagonal defect) red, 6 grey, 7
(heptagonal defect) blue, others purple; for large N this shows the defect
structure that decides the quality of a configuration.  Contacts and degrees
use neighbour lists, so N in the tens of thousands is fine.
SVG is hand-written; PNG is rasterised per pixel with NumPy and encoded with
zlib (no plotting library).  Same input -> byte-identical output.
"""

from __future__ import annotations

import math
import struct
import zlib

import numpy as np

from .geometry import normalize
from .sparse import max_dot_sparse, pairs_above


def delaunay_degrees(X: np.ndarray) -> np.ndarray:
    """Vertex degrees of the convex hull of the points (= spherical Delaunay
    triangulation).  Requires N >= 4 points in general position."""
    from scipy.spatial import ConvexHull
    n = len(X)
    if n < 4:
        return np.full(n, n - 1)
    S = ConvexHull(X).simplices
    E = np.unique(np.sort(np.vstack([S[:, [0, 1]], S[:, [1, 2]], S[:, [0, 2]]]), axis=1), axis=0)
    return np.bincount(E.ravel(), minlength=n)


_DEG_FILL = {5: "#d6402c", 6: "#9aa3ad", 7: "#2a6fdb"}


def _basis(view: np.ndarray):
    v = view / np.linalg.norm(view)
    a = np.array([1.0, 0.0, 0.0]) if abs(v[0]) < 0.9 else np.array([0.0, 1.0, 0.0])
    u = np.cross(v, a)
    u /= np.linalg.norm(u)
    w = np.cross(v, u)
    return v, u, w


def _cap_circle(p: np.ndarray, rho: float, k: int = 96) -> np.ndarray:
    a = np.array([1.0, 0.0, 0.0]) if abs(p[0]) < 0.9 else np.array([0.0, 1.0, 0.0])
    e1 = np.cross(p, a)
    e1 /= np.linalg.norm(e1)
    e2 = np.cross(p, e1)
    phi = np.linspace(0, 2 * np.pi, k + 1)
    return np.cos(rho) * p + np.sin(rho) * (np.outer(np.cos(phi), e1) + np.outer(np.sin(phi), e2))


def render_svg(X: np.ndarray, title: str = "", size: int = 360) -> str:
    X = normalize(X)
    n = len(X)
    m = max_dot_sparse(X)
    theta = float(np.arccos(np.clip(m, -1, 1)))
    rho = theta / 2
    ei, ej, _ = pairs_above(X, m - 1e-7)
    edges = list(zip(ei.tolist(), ej.tolist()))
    degs = delaunay_degrees(X)
    small = n <= 200
    k_circ = 96 if small else 20
    sw = 1.2 if small else 0.4
    R = size * 0.45
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{2 * size}" height="{size + 60}" '
           f'viewBox="0 0 {2 * size} {size + 60}">',
           f'<rect width="100%" height="100%" fill="#ffffff"/>',
           f'<text x="{size}" y="22" text-anchor="middle" font-family="sans-serif" font-size="15">'
           f'{title} N={n} theta={np.degrees(theta):.8f} deg, caps of radius theta/2</text>',
           f'<text x="{size}" y="42" text-anchor="middle" font-family="sans-serif" font-size="12">'
           f'Delaunay degree 5 red, 6 grey, 7 blue (#5={int(np.sum(degs == 5))}, #7={int(np.sum(degs == 7))})</text>']
    for vi, view in enumerate([np.array([0, 0, 1.0]), np.array([0, 0, -1.0])]):
        v, u, w = _basis(view)
        cx, cy = size * vi + size / 2, 60 + size / 2

        def proj(P):
            return cx + R * (P @ u), cy - R * (P @ w)

        out.append(f'<circle cx="{cx:.3f}" cy="{cy:.3f}" r="{R:.3f}" fill="#f4f6fa" stroke="#333" stroke-width="1"/>')
        pv = X @ v
        for i, p in enumerate(X):
            col = _DEG_FILL.get(int(degs[i]), "#8e44ad")
            if pv[i] < -math.sin(rho):
                continue  # cap entirely on the hidden side
            if pv[i] >= math.sin(rho) + 1e-12:
                # fully visible: the orthographic image of a circle is an ellipse with
                # centre proj(cos(rho) p), semi-axes R sin(rho) and R sin(rho) |p.v|,
                # minor axis along the projected direction of p
                ex, ey = proj((math.cos(rho) * p)[None, :])
                px, py = p @ u, -(p @ w)
                ang = math.degrees(math.atan2(py, px)) if px * px + py * py > 1e-24 else 0.0
                a_ = R * math.sin(rho)
                out.append(f'<ellipse cx="{ex[0]:.3f}" cy="{ey[0]:.3f}" rx="{a_ * pv[i]:.3f}" ry="{a_:.3f}" '
                           f'transform="rotate({ang:.3f} {ex[0]:.3f} {ey[0]:.3f})" fill="{col}55" '
                           f'stroke="{col}" stroke-width="{sw}"/>')
                continue
            C = _cap_circle(p, rho, k_circ)
            vis = C @ v >= 0
            xs, ys = proj(C)
            seg = []
            for k in range(len(C)):
                if vis[k]:
                    seg.append(f"{xs[k]:.3f},{ys[k]:.3f}")
                elif seg:
                    out.append(f'<polyline points="{" ".join(seg)}" fill="none" stroke="{col}" stroke-width="{sw}"/>')
                    seg = []
            if seg:
                closed = vis.all()
                tag = "polygon" if closed else "polyline"
                fill = f'{col}55' if closed else "none"
                out.append(f'<{tag} points="{" ".join(seg)}" fill="{fill}" stroke="{col}" stroke-width="{sw}"/>')
        for a, b in edges:  # contact edges as great-circle arcs on the visible side
            t = np.linspace(0, 1, 24 if small else 2)[:, None]
            P = normalize((1 - t) * X[a] + t * X[b])
            if np.all(P @ v >= 0):
                xs, ys = proj(P)
                out.append('<polyline points="' + " ".join(f"{x:.3f},{y:.3f}" for x, y in zip(xs, ys))
                           + f'" fill="none" stroke="#111" stroke-width="{0.8 if small else 0.25}"/>')
        for i, p in enumerate(X):
            if not small:
                break
            if p @ v >= 0:
                x, y = proj(p[None, :])
                out.append(f'<circle cx="{x[0]:.3f}" cy="{y[0]:.3f}" r="2.5" fill="#111"/>')
                out.append(f'<text x="{x[0] + 4:.3f}" y="{y[0] - 4:.3f}" font-family="sans-serif" '
                           f'font-size="9" fill="#555">{i}</text>')
        out.append(f'<text x="{cx:.3f}" y="{size + 56}" text-anchor="middle" font-family="sans-serif" '
                   f'font-size="12">view from {"+z" if vi == 0 else "-z"}</text>')
    out.append("</svg>")
    return "\n".join(out) + "\n"


def _png_bytes(img: np.ndarray) -> bytes:
    h, w, _ = img.shape
    raw = b"".join(b"\x00" + img[y].tobytes() for y in range(h))

    def chunk(tag, data):
        return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)

    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(raw, 9)) + chunk(b"IEND", b""))


def render_png(X: np.ndarray, size: int = 400) -> bytes:
    """Two orthographic views; each pixel is coloured by whether its sphere
    point lies in some cap of radius theta/2 (exact test ``<p, x_i> >= cos``)."""
    X = normalize(X)
    theta = float(np.arccos(np.clip(max_dot_sparse(X), -1, 1)))
    c = np.cos(theta / 2)
    img = np.full((size, 2 * size, 3), 255, dtype=np.uint8)
    lin = (np.arange(size) + 0.5) / size * 2 - 1
    gx, gy = np.meshgrid(lin / 0.95, -lin / 0.95)
    r2 = gx ** 2 + gy ** 2
    inside = r2 <= 1
    gz = np.sqrt(np.clip(1 - r2, 0, 1))
    for vi, sign in enumerate([1.0, -1.0]):
        v, u, w = _basis(np.array([0, 0, sign]))
        P = gx[..., None] * u + gy[..., None] * w + gz[..., None] * v
        D = P.reshape(-1, 3) @ X.T
        best = D.max(axis=1).reshape(size, size)
        shade = (0.55 + 0.45 * gz)
        base = np.stack([244 * shade, 246 * shade, 250 * shade], -1)
        cap = np.stack([90 * shade + 60, 140 * shade + 60, 230 * shade], -1)
        col = np.where((best >= c)[..., None], cap, base)
        edge = np.abs(best - c) < 0.004
        col[edge] = (20, 40, 120)
        centre = best > np.cos(0.02)
        col[centre] = (10, 10, 10)
        tile = img[:, vi * size:(vi + 1) * size]
        tile[inside] = np.clip(col[inside], 0, 255).astype(np.uint8)
    return _png_bytes(img)
