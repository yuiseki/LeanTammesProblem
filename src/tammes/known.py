"""Reference values: best known minimum angles for N points on S^2.

``BEST_KNOWN_DEG[n]`` is the best known minimum angle in degrees from the
public tables (Sloane's packing tables, Cohn's spherical-codes.org); see
``docs/REFERENCES.md`` for the sources and the verification status of each
entry.  ``PROVEN_OPTIMAL`` lists the N for which the value is a theorem.
These numbers are used only for *comparison*; no optimiser reads them.
"""

from __future__ import annotations

import math

import csv
from importlib import resources


def _load_table() -> tuple[dict[int, float], dict[int, float], dict[int, str]]:
    deg: dict[int, float] = {2: 180.0, 3: 120.0, 4: math.degrees(math.acos(-1 / 3)), 5: 90.0, 6: 90.0}
    cos: dict[int, float] = {2: -1.0, 3: -0.5, 4: -1 / 3, 5: 0.0, 6: 0.0}
    src: dict[int, str] = {k: "classical" for k in deg}
    text = resources.files("tammes.data").joinpath("best_known_dim3.csv").read_text(encoding="utf-8")
    rows = [ln for ln in text.splitlines() if ln and not ln.startswith("#")]
    for r in csv.DictReader(rows):
        n = int(r["n"])
        deg[n] = float(r["deg"])
        cos[n] = float(r["cos"])
        src[n] = r["source"].strip()
    # N = 11 is absent from Cohn's /plain list (present on the HTML page): T(11) = T(12) = arctan(2)
    deg.setdefault(11, math.degrees(math.acos(1 / math.sqrt(5))))
    cos.setdefault(11, 1 / math.sqrt(5))
    src.setdefault(11, "Danzer 1986 (value = T(12))")
    return deg, cos, src


# degrees, best known lower bounds (= optimal where proven); N = 2..1024 with gaps
BEST_KNOWN_DEG, BEST_KNOWN_COS, BEST_KNOWN_SOURCE = _load_table()

# N with a proof of optimality (see docs/SURVEY.md section 1).
PROVEN_OPTIMAL: dict[int, str] = {
    2: "trivial",
    3: "trivial",
    4: "Fejes Toth 1943",
    5: "Schutte & van der Waerden 1951",
    6: "Fejes Toth 1943",
    7: "Schutte & van der Waerden 1951",
    8: "Schutte & van der Waerden 1951",
    9: "Schutte & van der Waerden 1951",
    10: "Danzer 1963 (publ. 1986)",
    11: "Danzer 1963 (publ. 1986)",
    12: "Fejes Toth 1943",
    13: "Musin & Tarasov 2012",
    14: "Musin & Tarasov 2015",
    24: "Robinson 1961",
}

# Claimed proofs that public tables accept but that we have not checked.
CLAIMED_OPTIMAL: dict[int, str] = {
    15: "2026 Zenodo/GitHub mt0-svg/tammes-15 (self-described AI-generated; Cohn's table marks it proven)",
}

# Rigorous upper bounds we cite (degrees).  Only entries with a checked source.
UPPER_BOUNDS_DEG: dict[int, tuple[float, str]] = {
    18: (math.degrees(math.acos(317 / 500)), "LeanGeodesy Tammes18BV8.lean, Lean-kernel certified BV 3-point SDP"),
}

# N = 18 best known configuration (Tarnai & Gaspar; spherical-codes.org)
N18_BEST_KNOWN_COS = 0.648695832223


def best_known_deg(n: int) -> float | None:
    return BEST_KNOWN_DEG.get(n)


def best_known_dot(n: int) -> float | None:
    d = BEST_KNOWN_DEG.get(n)
    return None if d is None else math.cos(math.radians(d))


def fejes_toth_bound_deg(n: int) -> float:
    """Fejes Toth (1943) upper bound, valid for every n >= 3:
    theta <= acos( (cot^2(w) - 1) / 2 ),  w = n pi / (6 (n - 2))."""
    if n < 3:
        return 180.0
    w = n * math.pi / (6 * (n - 2))
    c = (1.0 / math.tan(w) ** 2 - 1.0) / 2.0
    return math.degrees(math.acos(max(-1.0, min(1.0, c))))


def upper_bound_deg(n: int) -> tuple[float, str]:
    """Best upper bound we have on file: a cited one, else Fejes Toth."""
    if n in PROVEN_OPTIMAL and n in BEST_KNOWN_DEG:
        return BEST_KNOWN_DEG[n], "optimal (" + PROVEN_OPTIMAL[n] + ")"
    if n in UPPER_BOUNDS_DEG:
        return UPPER_BOUNDS_DEG[n]
    return fejes_toth_bound_deg(n), "Fejes Toth 1943"
