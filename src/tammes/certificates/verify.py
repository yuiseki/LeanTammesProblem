#!/usr/bin/env python3
"""Independent exact verifier for Tammes lower-bound certificates.

TRUST BOUNDARY: this file imports only the Python standard library.  It does
not import NumPy, SciPy or any other ``tammes`` module, and it never uses
floating point for a decision.  It can be copied and run on its own:

    python3 verify.py cert.json

Certificate format (``tammes-cert/1``, JSON):

    {"schema": "tammes-cert/1",
     "n": 18,
     "vectors": [[a, b, c], ...],          # n nonzero integer vectors v_i
     "cos_bound": {"num": p, "den": q},    # rational c = p/q, q > 0, |c| < 1
     "angle_deg_lower": "49.556654"}       # optional decimal string D

The points are ``x_i = v_i / |v_i|``.  The verifier checks, in exact integer
arithmetic, that for every ``i < j``

    <v_i, v_j>  <=  c |v_i| |v_j|,                                     (*)

which states ``<x_i, x_j> <= c`` and hence ``min angle >= arccos(c)``.  If
``angle_deg_lower`` is present it also checks ``arccos(c) >= D`` degrees, using
a rigorous rational enclosure of pi (Machin's formula) and of cos (alternating
Taylor series).  (*) is decided without square roots:
  c >= 0: s <= 0, or s^2 q^2 <= p^2 |v_i|^2 |v_j|^2;
  c <  0: s < 0 and s^2 q^2 >= p^2 |v_i|^2 |v_j|^2,
where s = <v_i, v_j>.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction


def _dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def check_pairs(vectors, p: int, q: int):
    """Return (ok, first_failing_pair_or_None)."""
    n2 = [_dot(v, v) for v in vectors]
    for i in range(len(vectors)):
        for j in range(i + 1, len(vectors)):
            s = _dot(vectors[i], vectors[j])
            lhs = s * s * q * q
            rhs = p * p * n2[i] * n2[j]
            if p >= 0:
                ok = s <= 0 or lhs <= rhs
            else:
                ok = s < 0 and lhs >= rhs
            if not ok:
                return False, (i, j)
    return True, None


def _arctan_inv_bounds(k: int, terms: int):
    """Enclosure of arctan(1/k) from the alternating series (k >= 2)."""
    x = Fraction(1, k)
    s = Fraction(0)
    for m in range(terms):
        s += (-1) ** m * x ** (2 * m + 1) / (2 * m + 1)
    nxt = x ** (2 * terms + 1) / (2 * terms + 1)
    return (s, s + nxt) if terms % 2 == 0 else (s - nxt, s)


def pi_bounds(terms: int = 30):
    """pi = 16 arctan(1/5) - 4 arctan(1/239) (Machin), rigorous enclosure."""
    a_lo, a_hi = _arctan_inv_bounds(5, terms)
    b_lo, b_hi = _arctan_inv_bounds(239, terms)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


def cos_lower(x: Fraction, terms: int = 40) -> Fraction:
    """Rigorous lower bound of cos(x) for 0 <= x <= 4 (alternating series with
    decreasing terms once 2m > x; truncating after a negative term is low)."""
    assert 0 <= x <= 4
    s = Fraction(0)
    term = Fraction(1)
    for m in range(terms):
        if m > 0:
            term = -term * x * x / ((2 * m - 1) * (2 * m))
        s += term
    # with terms even, the last added term has m = terms-1 odd -> negative: s is a lower bound
    assert terms % 2 == 0
    return s


def check_angle(p: int, q: int, deg: Fraction) -> bool:
    """Decide arccos(p/q) >= deg (degrees) rigorously: equivalent to
    p/q <= cos(deg*pi/180) for 0 <= deg <= 180; we test against a lower bound
    of cos at an upper bound of the argument (cos is decreasing on [0, pi])."""
    if not (0 <= deg <= 180):
        return False
    _, pi_hi = pi_bounds()
    x_hi = deg * pi_hi / 180
    if x_hi > 4:
        return False
    return Fraction(p, q) <= cos_lower(x_hi)


def verify(cert: dict) -> dict:
    if cert.get("schema") != "tammes-cert/1":
        raise ValueError("unknown schema")
    V = [tuple(int(c) for c in v) for v in cert["vectors"]]
    n = int(cert["n"])
    if len(V) != n or n < 2:
        raise ValueError("vector count does not match n")
    if any(len(v) != 3 for v in cert["vectors"]):
        raise ValueError("vectors must have 3 integer coordinates")
    if any(_dot(v, v) == 0 for v in V):
        raise ValueError("zero vector")
    p, q = int(cert["cos_bound"]["num"]), int(cert["cos_bound"]["den"])
    if q <= 0 or not (-q < p < q):
        raise ValueError("need q > 0 and -1 < p/q < 1")
    ok, bad = check_pairs(V, p, q)
    out = {"n": n, "cos_bound": f"{p}/{q}", "pairs_ok": ok, "failing_pair": bad}
    if "angle_deg_lower" in cert:
        D = Fraction(cert["angle_deg_lower"])
        out["angle_deg_lower"] = cert["angle_deg_lower"]
        out["angle_ok"] = check_angle(p, q, D)
    out["valid"] = ok and out.get("angle_ok", True)
    return out


def main(argv=None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    if not argv:
        print(__doc__)
        return 2
    rc = 0
    for path in argv:
        with open(path) as fh:
            res = verify(json.load(fh))
        print(json.dumps(res))
        rc |= 0 if res["valid"] else 1
    return rc


if __name__ == "__main__":
    sys.exit(main())
