# LeanTammesProblem

Numerical lower-bound search for the **Tammes problem** — place N points on the
unit sphere S² so that the minimum angular separation is as large as possible —
together with exact, independently verifiable certificates.

It is the numerical counterpart of the Lean 4 library LeanGeodesy (sibling
folder `../LeanGeodesy`), which proves upper bounds (for example the
Lean-certified `T(18) < acos(317/500) ≈ 50.65414°`). Lower bounds found here are
exported as rational certificates intended for import into Lean.

This repository was moved from `__yuiseki/tammes-discovery` with its full git
history (2026-11-29); the Python package and the command are still `tammes`.

## Install

```bash
uv venv --python 3.11 && uv pip install -e ".[dev]"
```

Dependencies: NumPy and SciPy only.

## Usage

```bash
tammes optimize --n 18 --seed 42                 # basin hopping, writes results/n18.json
tammes optimize --n 18 --method multistart --param starts=50
tammes benchmark --n-min 2 --n-max 32 --seeds 5 --max-sweeps 20000
tammes compare --n 18                            # all methods, equal sweep budget
tammes verify results/n18.json                   # exact rational check, stdlib-only verifier
tammes certify results/n18.json --lean n18.lean  # tammes-cert/1 JSON (+ Lean source)
tammes render results/n18.json                   # SVG and PNG with caps of radius theta/2
```

## Layout

| Path | Content |
| --- | --- |
| `src/tammes/geometry.py` | projection, max dot, min angle, contact graph, invariants |
| `src/tammes/objectives.py` | LogSumExp and Riesz surrogates with analytic gradients, evaluation counter |
| `src/tammes/initialization.py` | random, Fibonacci, ring symmetry, add/delete a point |
| `src/tammes/optimization/` | local solvers (LSE+L-BFGS, RGD, Riesz, SLSQP, SLP polish) and global strategies (multi-start, basin hopping, simulated annealing) |
| `src/tammes/certificates/` | rationaliser, **independent verifier** (trust boundary), Lean export |
| `src/tammes/visualization.py` | deterministic SVG/PNG |
| `src/tammes/known.py`, `data/` | best known values (Cohn's and Sloane's tables), proven cases, upper bounds |
| `benchmarks/` | benchmark scripts; outputs in `results/` |
| `experiments/` | research-loop experiments (including the ones that failed) |
| `docs/` | SURVEY, REFERENCES, ALGORITHMS, BENCHMARKS, RESEARCH_LOG, CERTIFICATION, GLOBAL_OPTIMIZATION |

## Status

See `docs/BENCHMARKS.md` for measured numbers and `docs/RESEARCH_LOG.md` for
every experiment. Nothing here claims a new record unless the certificate in
`results/` verifies and the comparison is stated in the log.
