# Research log

Every experiment, including failures. Format: date, ID, question/hypothesis,
setup (command, budget, seeds), observation, analysis, decision.
"Observation" is what was measured; "analysis" is interpretation and may be
wrong. Unless stated otherwise all runs are **blind** (random or generic
initialisations, no known coordinates read), judged by `max_dot` over all
pairs, on one Apple-silicon machine (14 cores, runs in parallel processes
with BLAS threads = 1).

---

## 2026-11-28 — E0: infrastructure findings

* **E0.1 budget leak (bug, fixed).** Local solvers catch `BudgetExhausted`
  and return their best point; the basin-hopping loop then kept hopping with
  zero-cost solves (45 s for a "300-sweep" test). Fix: `local_solve` checks the
  budget before starting. Commit "Stop global loops when the sweep budget is
  exhausted inside a local solve".
* **E0.2 N = 2 NaN (bug, fixed).** `max_dot = −1.0000000000000002` (rounding)
  made `arccos` return NaN in the benchmark summary. Fix: clip to `[−1, 1]`.
* **E0.3 single local solves, one random start (seed 1), then SLP polish**
  (`scratchpad` probe, kept here because it shaped the design):

  | N | lse → polish | rgd → polish | riesz(s=12) → polish | slsqp → polish | best known |
  | --- | --- | --- | --- | --- | --- |
  | 13 | 56.95185 | 56.88666 | 56.48325 | 56.37959 | 57.13670 |
  | 18 | 49.5566547684 | 49.5566547684 | 49.5566547684 | 49.49732 | 49.5566547684 |
  | 24 | 43.6907671077 | 43.6907671077 | 43.6907671077 | 43.6907671077 | 43.6907671077 |
  | 32 | 37.4752139749 | 37.4752139749 | 37.46461 | 37.18863 | 37.4752139748 |

  Observation: the smooth surrogates alone stop 0.01–1° short (LSE at t = 1e-3:
  N = 18 gives 49.525°); the LP polish closes that gap to ~1e-10° whenever the
  surrogate ended in the right basin. SLSQP from a random start often ends at
  a point where the SLP polish makes no progress (a KKT point of the max-min
  problem that is not the record). Decision: every method is benchmarked with
  the same SLP polish; the surrogate's job is to choose the basin.
* **E0.4 large N, one start** (lse → polish, seed 0): N = 64: 26.0525°
  (record 26.2350°); 128: 18.5340° (18.6350°); 256: 13.1718° (13.2400°); 512:
  9.3450° (9.3701°); 1024: 6.62453° (6.65525°) in 161 s, of which 4.7 s
  surrogate and the rest LP polish. Riesz(s=12) → polish was better at 64 and
  128 (26.0954°, 18.5967°), worse at 256–1024. Analysis: at N ≥ 512 the LP
  polish dominates the cost; an LP counts as one sweep in the budget but costs
  far more, so large-N comparisons must also report time.
* **E0.5 N = 11 missing from the reference table.** Cohn's `/plain` list has
  no row for N = 11 (it is on the HTML page). B1 therefore has no success
  numbers for N = 11; the value `arctan 2 = 63.4349488229°` (= T(12), Danzer)
  was added to `known.py` afterwards.

## 2026-11-28 — E1: baselines (B1 in BENCHMARKS.md)

Setup: N = 2..32, methods lse, riesz, slsqp, rgd, bh, sa, 10 seeds, 20 000
sweeps, blind. Observation and analysis in `BENCHMARKS.md` B1. Main points
for the research loop:

* All baselines that use LSE or SLSQP + SLP polish reach every best known
  value for N ≤ 32 within the budget in at least one seed → level L2
  (proven optima) and L3 (open N, best known values found independently)
  are reached for N ≤ 32. No value was exceeded.
* Failure analysis: failures are basin failures, not precision failures —
  when a run misses the record, it is at a different polished local optimum
  (gap 1e-3..0.5°), not slightly below the record.
* Riesz s = 12 is deterministic in effect (one dominant basin). Hypothesis A
  (continuation in s) is therefore well motivated: does increasing s move the
  dominant basin to the Tammes record?

## 2026-11-28 — P5.1: census of N = 18 local optima

Command: `python experiments/p5_n18/census.py --starts 2000 --local lse`
(random starts, LSE t = 1e-3, SLP polish; 165 s, 1.27 M sweeps) →
`results/p5_census_n18_lse_random_s0.json`.

| θ (deg) | count / 2000 | contacts (tol 1e-8) | rattlers |
| --- | --- | --- | --- |
| 49.5566547684 | 1192 | 34 | 0 |
| 49.4973219703 | 592 | 39 | 0 |
| 48.9058649072 | 3 | 36 | 0 |
| 48.8182280065 | 13 | 35 | 0 |
| 48.7447486356 | many singletons | 31–32 | 1–2 |
| … (127 signature classes in total) | | | |

Observation: no configuration above the record; 59.6% of starts end at the
record, 29.6% at a second optimum 0.0593° lower. Caveat: the signature
(sorted inner products) separates configurations that differ only in rattler
positions, so the 127 classes over-count geometrically distinct optima (all
48.7447° classes have rattlers). Decision: P5 continues with other local
solvers and structured moves; the census is the baseline of "local optima
seen".
