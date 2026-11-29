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

**Current mission (2026-11-29): algorithm discovery.** The goal is a general
algorithm for *any* N ≥ 2 (input N; output N cap centres on S² and the common
angular radius θ/2), evaluated by the angle reached, the gap to the best
known value, time, complexity, escape from local optima, dependence on the
start, scalability to thousands of points and generalisation to N not used
for tuning. No configuration is hard-coded; numerical results are not
claimed optimal. See `docs/RESEARCH_LOG.md` (from "Mission reset").

## Lean: `T(18) ≤ 50.6542°`

The Lean 4 project at the repository root (Lean and Mathlib v4.35.0) proves
`LeanTammesProblem.tammes18_upper`: any 18 unit vectors in ℝ³ pairwise at angle
at least `b°` satisfy `b ≤ 50.6542`, improving Robinson's (1961) `50.68095°`.
The proof checks a degree-8 Bachoc–Vallentin three-point SDP certificate in the
kernel by `decide` (`LeanTammesProblem/Tammes18/`, ported from LeanGeodesy).

- `Challenge.lean`: the statement, with Mathlib definitions only (it is Leaps in
  Bounds' `RadicalUpperBound 18 [(253271, 1)] 5000` unfolded);
- `Solution.lean`: the proved theorem; `comparator.json` lists it for
  [Comparator](https://github.com/leanprover/comparator), with the axioms
  `propext`, `Classical.choice` and `Quot.sound` only;
- `formalization.yaml`: metadata for the [Palomar](https://palomar-registry.org)
  registry, submitted through https://submit.palomar-registry.org/.

```bash
lake exe cache get && lake build
```

## Install

```bash
uv venv --python 3.11 && uv pip install -e ".[dev]"
```

Dependencies: NumPy and SciPy only.

## Usage

```bash
tammes solve --n 5000 --max-time 600            # scalable any-N pipeline, JSON + SVG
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
| `src/tammes/sparse.py` | neighbour-list (KD-tree) objectives and polishers: O(N log N) per evaluation |
| `src/tammes/optimization/scalable.py` | any-N pipeline: Riesz s=3 → LSE → LSE continuation, patch hopping |
| `src/tammes/optimization/` | local solvers (LSE+L-BFGS, RGD, Riesz, SLSQP, SLP polish) and global strategies (multi-start, basin hopping, simulated annealing) |
| `src/tammes/certificates/` | rationaliser, **independent verifier** (trust boundary), Lean export |
| `src/tammes/visualization.py` | deterministic SVG/PNG from the coordinates; caps coloured by Delaunay degree (5/6/7) |
| `src/tammes/known.py`, `data/` | best known values (Cohn's and Sloane's tables), proven cases, upper bounds |
| `benchmarks/` | benchmark scripts; outputs in `results/` |
| `experiments/` | research-loop experiments (including the ones that failed) |
| `docs/` | SURVEY, REFERENCES, ALGORITHMS, BENCHMARKS, RESEARCH_LOG, CERTIFICATION, GLOBAL_OPTIMIZATION |

## Status

See `docs/BENCHMARKS.md` for measured numbers and `docs/RESEARCH_LOG.md` for
every experiment. Nothing here claims a new record unless the certificate in
`results/` verifies and the comparison is stated in the log.
