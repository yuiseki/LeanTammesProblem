import json
from fractions import Fraction

import numpy as np
import pytest

from tammes.certificates import verify as V
from tammes.certificates.lean_export import to_lean
from tammes.certificates.rationalize import make_certificate
from tammes.optimization import optimize


def test_verifier_is_stdlib_only():
    src = open(V.__file__).read()
    for bad in ("numpy", "scipy", "from tammes", "import tammes", "float("):
        assert bad not in src


def test_pi_and_cos_bounds():
    lo, hi = V.pi_bounds()
    assert lo < Fraction(314159265358979324, 10**17) and hi > Fraction(314159265358979323, 10**17)
    assert hi - lo < Fraction(1, 10**30)
    assert V.cos_lower(Fraction(0)) == 1
    assert float(V.cos_lower(Fraction(1))) == pytest.approx(0.5403023058681398)


def test_octahedron_exact():
    cert = {"schema": "tammes-cert/1", "n": 6,
            "vectors": [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]],
            "cos_bound": {"num": 0, "den": 1}, "angle_deg_lower": "89.9999999999"}
    # an exact boundary value (90) cannot be decided by enclosures; that is conservative, not unsound
    assert V.verify(cert)["valid"]
    cert["angle_deg_lower"] = "90.000001"
    assert not V.verify(cert)["valid"]


def test_tetrahedron_negative_cos():
    cert = {"schema": "tammes-cert/1", "n": 4, "vectors": [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]],
            "cos_bound": {"num": -1, "den": 3}, "angle_deg_lower": "109.47122063"}
    assert V.verify(cert)["valid"]
    cert["cos_bound"] = {"num": -334, "den": 1000}  # tighter than truth: must fail
    assert not V.verify(cert)["pairs_ok"]


def test_roundtrip_n13_and_mutations():
    X, *_ = optimize(13, "multistart", seed=0, starts=5)
    cert = make_certificate(X)
    res = V.verify(json.loads(json.dumps(cert)))
    assert res["valid"]
    bad = json.loads(json.dumps(cert))
    bad["vectors"][3] = bad["vectors"][4]  # duplicate point
    assert not V.verify(bad)["valid"]
    bad = json.loads(json.dumps(cert))
    bad["cos_bound"]["num"] -= 10 ** 6  # claim too strong
    assert not V.verify(bad)["valid"]
    assert "tammesCert13Vecs" in to_lean(cert)


def test_lean_standalone_export_shape():
    from tammes.certificates.lean_export import to_lean_standalone
    cert = {"schema": "tammes-cert/1", "n": 4, "vectors": [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]],
            "cos_bound": {"num": -1, "den": 3}}
    src = to_lean_standalone(cert)
    assert "theorem pairs_ok : allPairs pairOK V = true := by decide" in src
    assert "native_decide" not in src
