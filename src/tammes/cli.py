"""Command-line interface: ``tammes optimize|solve|benchmark|compare|verify|render|certify``."""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

import numpy as np


def _parse_kv(items):
    out = {}
    for it in items or []:
        k, v = it.split("=", 1)
        try:
            out[k] = json.loads(v)
        except json.JSONDecodeError:
            out[k] = v
    return out


def cmd_optimize(a):
    from .optimization import optimize
    from .results import make_result, save

    kw = _parse_kv(a.param)
    t = time.perf_counter()
    X, trace, counter = optimize(a.n, a.method, seed=a.seed, max_sweeps=a.max_sweeps, max_time=a.max_time, **kw)
    res = make_result(X, method=a.method, seed=a.seed, config={"n": a.n, "method": a.method, **kw,
                      "max_sweeps": a.max_sweeps, "max_time": a.max_time},
                      counter=counter, time_s=time.perf_counter() - t,
                      extra={"local_optima_max_dot": trace.local_optima})
    out = a.out or f"results/n{a.n}.json"
    save(res, out)
    print(f"N={a.n} theta={res['theta_deg']:.10f} deg (best known {res['best_known_deg']}) "
          f"max_dot={res['max_dot']:.15f} sweeps={counter.sweeps} time={res['time_s']:.2f}s -> {out}")


def cmd_solve(a):
    """The scalable any-N pipeline (blind, time-bounded); writes JSON and SVG."""
    from .optimization.scalable import solve_any
    from .results import make_result, save
    from .visualization import render_svg

    X, info = solve_any(a.n, seed=a.seed, max_time=a.max_time, hop=a.max_time is not None)
    res = make_result(X, method="solve_any", seed=a.seed, config={"n": a.n, "max_time": a.max_time},
                      time_s=info["time"], extra={"solve_info": info})
    out = a.out or f"results/solve_n{a.n}.json"
    save(res, out)
    if not a.no_svg:
        Path(out).with_suffix(".svg").write_text(render_svg(X, title="solve_any"))
    bk = res["best_known_deg"]
    print(f"N={a.n} theta={res['theta_deg']:.10f} deg (best known {bk}; theta/Fejes-Toth "
          f"{res['ratio_to_fejes_toth']}) time={info['time']:.1f}s -> {out}")


def cmd_benchmark(a):
    from .bench import run_benchmark

    ns = list(range(a.n_min, a.n_max + 1)) if not a.ns else [int(x) for x in a.ns.split(",") if x.strip()]
    run_benchmark(ns, methods=[m for m in a.methods.split(",") if m], seeds=range(a.seed_start, a.seed_start + a.seeds), max_sweeps=a.max_sweeps,
                  out=a.out, params=_parse_kv(a.param), workers=a.workers, max_time=a.max_time)


def cmd_compare(a):
    from .bench import run_benchmark

    run_benchmark([a.n], methods=[m for m in a.methods.split(",") if m], seeds=range(a.seed_start, a.seed_start + a.seeds), max_sweeps=a.max_sweeps,
                  out=a.out or f"results/compare_n{a.n}.json", params=_parse_kv(a.param), workers=a.workers,
                  max_time=a.max_time)


def cmd_verify(a):
    from .certificates.rationalize import make_certificate
    from .certificates.verify import verify
    from .results import load

    rc = 0
    for path in a.paths:
        d = load(path)
        if d.get("schema") == "tammes-cert/1":
            cert = d
        else:
            cert = make_certificate(np.array(d["points"]), bits=a.bits)
        res = verify(cert)
        print(json.dumps(res))
        rc |= 0 if res["valid"] else 1
    return rc


def cmd_certify(a):
    from .certificates.lean_export import to_lean
    from .certificates.rationalize import make_certificate
    from .certificates.verify import verify
    from .results import load

    d = load(a.path)
    cert = make_certificate(np.array(d["points"]), bits=a.bits)
    res = verify(cert)
    out = Path(a.out or Path(a.path).with_suffix(".cert.json"))
    out.write_text(json.dumps(cert) + "\n")
    if a.lean:
        Path(a.lean).write_text(to_lean(cert))
        from .certificates.lean_export import to_lean_standalone

        Path(str(a.lean).replace(".lean", "_standalone.lean")).write_text(to_lean_standalone(cert))
    print(json.dumps(res), "->", out)
    return 0 if res["valid"] else 1


def cmd_render(a):
    from .results import load
    from .visualization import render_png, render_svg

    d = load(a.path)
    X = np.array(d["points"])
    base = Path(a.out) if a.out else Path(a.path).with_suffix("")
    Path(str(base) + ".svg").write_text(render_svg(X, title=d.get("method", "")))
    if len(X) <= 5000:
        Path(str(base) + ".png").write_bytes(render_png(X))
        print(f"wrote {base}.svg and {base}.png")
    else:  # caps would be ~1 pixel: the per-pixel PNG shows nothing useful
        print(f"wrote {base}.svg (PNG skipped for N > 5000)")


def main(argv=None):
    p = argparse.ArgumentParser(prog="tammes", description=__doc__)
    sub = p.add_subparsers(dest="cmd", required=True)

    o = sub.add_parser("optimize")
    o.add_argument("--n", type=int, required=True)
    o.add_argument("--seed", type=int, default=0)
    o.add_argument("--method", default="bh")
    o.add_argument("--max-sweeps", type=int, default=None)
    o.add_argument("--max-time", type=float, default=None)
    o.add_argument("--param", action="append", help="key=value (JSON value), e.g. hops=50")
    o.add_argument("--out")
    o.set_defaults(f=cmd_optimize)

    so = sub.add_parser("solve", help="scalable pipeline for any N (neighbour lists, patch hopping)")
    so.add_argument("--n", type=int, required=True)
    so.add_argument("--seed", type=int, default=0)
    so.add_argument("--max-time", type=float, default=None, help="total seconds; enables patch hopping")
    so.add_argument("--no-svg", action="store_true")
    so.add_argument("--out")
    so.set_defaults(f=cmd_solve)

    for name, f in (("benchmark", cmd_benchmark), ("compare", cmd_compare)):
        b = sub.add_parser(name)
        if name == "benchmark":
            b.add_argument("--n-min", type=int, default=2)
            b.add_argument("--n-max", type=int, default=32)
            b.add_argument("--ns", help="comma-separated list (overrides n-min/n-max)")
            b.add_argument("--methods", default="multistart,bh,sa")
        else:
            b.add_argument("--n", type=int, required=True)
            b.add_argument("--methods", default="lse,rgd,riesz,slsqp,multistart,bh,sa")
        b.add_argument("--seeds", type=int, default=5)
        b.add_argument("--seed-start", type=int, default=0)
        b.add_argument("--max-sweeps", type=int, default=20000)
        b.add_argument("--param", action="append")
        b.add_argument("--workers", type=int, default=1)
        b.add_argument("--max-time", type=float, default=None, help="per-run time limit (s)")
        b.add_argument("--out")
        b.set_defaults(f=f)

    v = sub.add_parser("verify", help="exactly verify a result or certificate file")
    v.add_argument("paths", nargs="+")
    v.add_argument("--bits", type=int, default=40)
    v.set_defaults(f=cmd_verify)

    c = sub.add_parser("certify", help="write a tammes-cert/1 certificate (and optional Lean file)")
    c.add_argument("path")
    c.add_argument("--bits", type=int, default=40)
    c.add_argument("--out")
    c.add_argument("--lean")
    c.set_defaults(f=cmd_certify)

    r = sub.add_parser("render")
    r.add_argument("path")
    r.add_argument("--out")
    r.set_defaults(f=cmd_render)

    a = p.parse_args(argv)
    rc = a.f(a)
    sys.exit(rc or 0)


if __name__ == "__main__":
    main()
