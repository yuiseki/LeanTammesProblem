"""Untrusted producer: float configuration -> ``tammes-cert/1`` certificate.

Rounds ``2^bits * x_i`` to integers, computes the exact maximal signed cosine
of the rounded vectors as a square-root-free rational, and picks a rational
``c`` just above it (so the certificate is valid by construction, but the
*verifier* re-checks it independently).
"""

from __future__ import annotations

import math
from fractions import Fraction

import numpy as np


def _isqrt_frac_upper(r: Fraction, den: int) -> Fraction:
    """Smallest k/den with (k/den)^2 >= r, r >= 0."""
    k = math.isqrt(r.numerator * den * den // r.denominator)
    while Fraction(k, den) ** 2 < r:
        k += 1
    return Fraction(k, den)


def _isqrt_frac_lower(r: Fraction, den: int) -> Fraction:
    k = math.isqrt(r.numerator * den * den // r.denominator)
    while k > 0 and Fraction(k, den) ** 2 > r:
        k -= 1
    return Fraction(k, den)


def integer_vectors(X: np.ndarray, bits: int = 40) -> list[list[int]]:
    S = 2 ** bits
    return [[int(round(float(c) * S)) for c in row] for row in np.asarray(X, dtype=float)]


def exact_max_cos_squared(V) -> tuple[int, Fraction]:
    """Return (sign, r) with the max signed cosine equal to sign*sqrt(r)."""
    n2 = [v[0] ** 2 + v[1] ** 2 + v[2] ** 2 for v in V]
    best_pos = None
    best_neg = None  # smallest |cos| among negative pairs
    for i in range(len(V)):
        for j in range(i + 1, len(V)):
            s = V[i][0] * V[j][0] + V[i][1] * V[j][1] + V[i][2] * V[j][2]
            r = Fraction(s * s, n2[i] * n2[j])
            if s > 0:
                best_pos = r if best_pos is None or r > best_pos else best_pos
            elif s == 0:
                best_pos = Fraction(0) if best_pos is None else best_pos
            else:
                best_neg = r if best_neg is None or r < best_neg else best_neg
    if best_pos is not None:
        return 1, best_pos
    return -1, best_neg


def make_certificate(X: np.ndarray, bits: int = 40, den_digits: int = 15, angle_digits: int | None = 9) -> dict:
    V = integer_vectors(X, bits)
    sign, r = exact_max_cos_squared(V)
    den = 10 ** den_digits
    c = _isqrt_frac_upper(r, den) if sign > 0 else -_isqrt_frac_lower(r, den)
    cert = {"schema": "tammes-cert/1", "n": len(V), "vectors": V,
            "cos_bound": {"num": c.numerator, "den": c.denominator}}
    if angle_digits is not None:
        # decimal lower bound slightly below the float angle; verifier decides
        deg = math.degrees(math.acos(float(c)))
        D = math.floor(deg * 10 ** angle_digits - 2) / 10 ** angle_digits
        cert["angle_deg_lower"] = f"{D:.{angle_digits}f}"
    return cert
