# Algorithms as implemented

Every method below is judged by the same function: `max_dot(X) =
max_{i<j} ⟨x_i, x_j⟩` over **all** pairs of the returned configuration
(`tammes.geometry.max_dot`), reported as `θ = acos(max_dot)`.

**Budget unit.** `Counter` counts *sweeps*: one value evaluation (`nfev`), one
value+gradient evaluation (`ngev`) or one LP solve (`nlp`) counts as 1. A run
stops when `nfev + ngev + nlp ≥ max_sweeps` (or a wall-clock limit). An LP
is more expensive than a gradient for large N, so wall-clock time is reported
alongside.

## Local solvers (`src/tammes/optimization/local.py`)

| Name | Internal objective | Constraints / parametrisation | Stopping rule | Hyperparameters (default) |
| --- | --- | --- | --- | --- |
| `lse` | `F_t(X) = t log Σ_{i<j} exp(⟨x_i,x_j⟩/t)`; `M ≤ F_t ≤ M + t log(N(N−1)/2)` | unconstrained `y`, `x = y/‖y‖`; gradient by chain rule `(I − xxᵀ)∇F/‖y‖` | L-BFGS-B: `gtol` 1e-12, `ftol` 1e-15, `maxiter` | `t = 1e-3`, `maxiter = 3000`, `maxcor = 20` |
| `rgd` | same `F_t` | Riemannian gradient on `(S²)^N`, retraction `x/‖x‖` | ‖grad‖ < 1e-10, no decrease, or `maxiter` | `t = 1e-3`, `maxiter = 5000`, Armijo `c = 1e-4`, step ×2 after success, ×½ in backtracking |
| `riesz` | `log E_s`, `E_s = Σ ‖x_i−x_j‖^{-s}` computed as a log-sum-exp (no overflow) | as `lse` | as `lse` | `s = 12` |
| `slsqp` | epigraph: `min t` | `t − ⟨x_i,x_j⟩ ≥ 0` for **all** pairs (or pairs within a margin), `‖x_i‖² = 1`; analytic Jacobians | SciPy SLSQP `ftol` 1e-14, `maxiter` 500; returns the start if the end is worse | `pair_margin = None` (all pairs) |
| `slp` (polish) | epigraph LP of the linearisation `⟨x_i,x_j⟩ + ⟨x_j,d_i⟩ + ⟨x_i,d_j⟩ ≤ t` | tangency `⟨x_i,d_i⟩ = 0`, box `‖d‖_∞ ≤ r`; candidate pairs: those with `⟨x_i,x_j⟩ ≥ M − 2(2√3 r + 3r²)` (the pairs whose inner product can reach the max within the step); retraction `x/‖x‖` | accept iff the true all-pairs max decreases; else `r ← r/4`; stop at `r < 1e-13` or 400 LPs | `r0 = 0.05`, `r ≤ 0.2`, HiGHS |

Gradients are analytic and tested against central differences
(`tests/test_objectives.py`).

`local_solve(X0, local, polish=True)` = surrogate solver, then `slp` polish.
Global strategies use it.

## Global strategies (`src/tammes/optimization/global_search.py`)

| Name | Description | Hyperparameters (default) |
| --- | --- | --- |
| multistart (`multistart`, or a local name: `lse`, `riesz`, …) | independent seeded inits → `local_solve`; keep the best | `starts`, `init` (`random`), `local` (`lse`) |
| `bh` basin hopping [WD97] | from the current local optimum, tangent Gaussian perturbation of a fraction `frac` of the points with scale `sigma`, then `local_solve`; Metropolis acceptance on `max_dot` | `sigma` = ½ current θ (rad), `frac = 1`, `temperature = 2e-3`, `hops` |
| `sa` simulated annealing [KGV83] | single-point tangent moves directly on `max_dot` (row maxima updated incrementally), geometric cooling `T0 → T1`, step `∝ √(T/T0)`; one SLP polish of the best state at the end | `T0 = 0.02`, `T1 = 1e-6`, step0 = ½·√(4π/N), `steps` |

In the benchmark runner (`src/tammes/bench.py`) every method runs until the
common sweep budget; SA gets `steps = 0.9 · budget · N` (one sweep per N moves).

## Initialisations (`src/tammes/initialization.py`)

| Name | Description |
| --- | --- |
| `random` | normalised Gaussians (Haar measure) |
| `fibonacci` | golden-angle spiral, random rotation |
| `rings` | generic C_k construction from N only: `N = m·k + p`, `p ∈ {0,1,2}` poles, `m` rings at evenly spaced polar angles, alternate rings twisted by π/k, `k` random among admissible values, 1e-3 jitter |
| `add_point(X_{N−1})` | insert at the approximate deepest hole (sampling + subgradient steps) |
| `delete_point(X_{N+1})` | remove the point whose removal minimises the remaining max |

No initialiser reads a known optimal configuration. Runs started from known
coordinates (only for certificate tests and local-optimum analysis) carry
`provenance: warm_start:<source>`.

## Research-loop methods

Hypotheses A–E and their implementations are described with their results in
`RESEARCH_LOG.md`; code that did not help is kept under `experiments/`.
