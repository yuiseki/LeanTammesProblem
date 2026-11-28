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
