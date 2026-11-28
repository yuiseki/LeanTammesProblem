import json
import subprocess
import sys

import numpy as np

from tammes.visualization import render_png, render_svg

OCTA = np.array([[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]], float)


def test_render_deterministic():
    assert render_svg(OCTA) == render_svg(OCTA)
    a, b = render_png(OCTA, 64), render_png(OCTA, 64)
    assert a == b and a[:8] == b"\x89PNG\r\n\x1a\n"


def test_cli_end_to_end(tmp_path):
    out = tmp_path / "n7.json"
    run = lambda *a: subprocess.run([sys.executable, "-m", "tammes.cli", *a], capture_output=True, text=True)
    r = run("optimize", "--n", "7", "--seed", "1", "--method", "bh", "--param", "hops=3", "--out", str(out))
    assert r.returncode == 0, r.stderr
    d = json.loads(out.read_text())
    assert d["schema"] == "tammes-result/1" and len(d["points"]) == 7
    assert run("verify", str(out)).returncode == 0
    assert run("render", str(out)).returncode == 0
    assert (tmp_path / "n7.svg").exists() and (tmp_path / "n7.png").exists()
