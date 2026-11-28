"""Machine-readable result files (JSON, schema ``tammes-result/1``)."""

from __future__ import annotations

import json
import platform
import subprocess
from pathlib import Path

import numpy as np

from .geometry import contact_graph, max_dot, normalize, rattlers
from .known import PROVEN_OPTIMAL, best_known_deg, upper_bound_deg

SCHEMA = "tammes-result/1"


def git_commit() -> str | None:
    try:
        out = subprocess.run(["git", "rev-parse", "--short", "HEAD"], capture_output=True, text=True,
                             cwd=Path(__file__).resolve().parent, timeout=5)
        return out.stdout.strip() or None
    except Exception:
        return None


def software() -> dict:
    import scipy

    return {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__,
            "git": git_commit(), "machine": platform.machine()}


def summarize(X: np.ndarray) -> dict:
    X = normalize(X)
    n = len(X)
    md = max_dot(X)
    deg = float(np.degrees(np.arccos(np.clip(md, -1, 1))))
    best = best_known_deg(n)
    ub, ub_src = upper_bound_deg(n)
    contacts = contact_graph(X, 1e-8)
    return {
        "n": n,
        "max_dot": md,
        "theta_rad": float(np.arccos(np.clip(md, -1, 1))),
        "theta_deg": deg,
        "best_known_deg": best,
        "gap_to_best_known_deg": None if best is None else best - deg,
        "proven_optimal": n in PROVEN_OPTIMAL,
        "upper_bound_deg": ub,
        "upper_bound_source": ub_src,
        "contacts_1e-8": len(contacts),
        "rattlers_1e-8": rattlers(X, 1e-8),
    }


def make_result(X, *, method: str, seed: int | None, config: dict, counter=None, time_s=None,
                provenance: str = "blind", extra: dict | None = None) -> dict:
    X = normalize(X)
    r = {"schema": SCHEMA, **summarize(X), "method": method, "seed": seed, "config": config,
         "provenance": provenance, "time_s": time_s,
         "counts": None if counter is None else counter.as_dict(),
         "software": software(),
         "points": [[float(v) for v in row] for row in X]}
    if extra:
        r.update(extra)
    return r


def save(result: dict, path: str | Path) -> Path:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(result, indent=1, allow_nan=False) + "\n")
    return path


def load(path: str | Path) -> dict:
    return json.loads(Path(path).read_text())


def load_points(path: str | Path) -> np.ndarray:
    return np.array(load(path)["points"], dtype=float)
