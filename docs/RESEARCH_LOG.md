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

## 2026-11-28 — E2: P4 round 1, hypotheses A–E on the hard N

Setup: N ∈ {13, 19, 21, 25, 26, 28, 29, 31} (lowest basin-hit rates in B1),
10 seeds, 20 000 sweeps, blind, every method with SLP polish.
`NS=13,19,21,25,26,28,29,31 ./benchmarks/run_p4.sh` →
`results/p4_round1_hardN.json`.

Successes out of 10 (record reached within 1e-6°):

| method | hypothesis | 13 | 19 | 21 | 25 | 26 | 28 | 29 | 31 | total /80 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| lse | baseline | 10 | 10 | 10 | 5 | 7 | 6 | 10 | 10 | 68 |
| slsqp | baseline | 10 | 10 | 10 | 6 | 10 | 10 | 10 | 5 | **71** |
| riesz (s=12) | baseline | 0 | 0 | 0 | 10 | 0 | 0 | 0 | 0 | 10 |
| bh | baseline | 10 | 10 | 10 | 4 | 9 | 4 | 10 | 10 | 67 |
| lse_cont (t 0.1→1e-4) | A | 0 | 10 | 0 | 0 | 0 | 0 | 0 | 10 | 20 |
| riesz_cont (s 2→512) | A | 0 | 10 | 0 | 0 | 0 | 0 | 10 | 10 | 30 |
| lse_short (t=1e-2, 200 it) → SLP | B | 10 | 10 | 0 | 10 | 10 | 8 | 0 | 0 | 48 |
| bh_rr (remove–reinsert at deepest hole) | D | 0 | 3 | 4 | 0 | 0 | 0 | 4 | 3 | 14 |
| bh_patch (perturb a 4-point neighbourhood) | D | 10 | 10 | 10 | 4 | 6 | 8 | 10 | 10 | 68 |
| bh_mixed (rr / patch / gauss) | D | 10 | 10 | 10 | 2 | 7 | 5 | 9 | 10 | 63 |
| pop (population, plane crossover, signature dedup) | E | 10 | 10 | 10 | 3 | 8 | 8 | 9 | 10 | 68 |

Median seconds to the record (where reached) are of the same order for lse,
bh, bh_patch, pop (0.1–1.5 s); slsqp is slower on the hard N (2–13 s).

Analysis:

* **A (continuation) rejected in this form.** Starting at a large temperature
  or small s makes the surrogate nearly convex in effect: all starts fall into
  one basin (all-or-nothing columns, like Riesz s = 12). Continuation removes
  the diversity that multistart relies on. When that one basin is the record
  it is the fastest method (N = 19, 31), otherwise it never succeeds.
* **B (contact-aware early switch) is N-dependent, not better.** Stopping the
  surrogate early at t = 1e-2 and handing over to the LP active-set polish
  solved N = 25 and 26 in every seed (the baselines: 4–7) but never solved
  21, 29, 31. Same mechanism as A: the temperature selects the basin.
* **D remove–reinsert rejected** (14/80): reinserting at the deepest hole
  followed by a full local solve mostly returns to worse optima; the patch
  move is neutral (68 vs bh 67).
* **E population neutral** (68/80): no gain over plain multistart at this
  budget.
* New hypothesis **A2**: since each temperature fails on a different set of
  N, a *portfolio* of temperatures across multistart starts should combine
  their strengths. Implemented as `lse_mix` (t log-uniform in [1e-3, 3e-2] per
  start) and `bh_mix`; tested in E3 together with fixed t = 3e-3, 1e-2, 3e-2.
* C (cross-N transfer) is not in round 1; tested separately (E4).

Decision: keep lse/bh/slsqp as baselines; keep A/B/D/E code for now (used by
E3/E4) and move the rejected variants to `experiments/` after E3.

## 2026-11-28 — E3: P4 round 2, temperature portfolio (A2)

Setup as E2 (same N, seeds 0–9, 20 000 sweeps) →
`results/p4_round2_temperature.json`. Table: `python benchmarks/success_table.py results/p4_round1_hardN.json results/p4_round2_temperature.json`.

| method | 13 | 19 | 21 | 25 | 26 | 28 | 29 | 31 | total /80 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| lse (t = 1e-3) | 10 | 10 | 10 | 5 | 7 | 6 | 10 | 10 | 68 |
| lse t = 3e-3 | 10 | 10 | 0 | 10 | 10 | 8 | 10 | 10 | 68 |
| lse t = 1e-2 | 10 | 10 | 0 | 9 | 10 | 8 | 0 | 0 | 47 |
| lse t = 3e-2 | 10 | 10 | 0 | 10 | 0 | 0 | 0 | 0 | 30 |
| lse_mix (t ~ logU[1e-3, 3e-2] per start) | 10 | 10 | 7 | 10 | 8 | 7 | 8 | 10 | 70 |
| bh_mix (basin hopping, lse_mix local) | 10 | 10 | 6 | 10 | 10 | 10 | 8 | 10 | **74** |
| slsqp (best baseline in E2) | 10 | 10 | 10 | 6 | 10 | 10 | 10 | 5 | 71 |

Observation: the temperature is a basin selector: N = 21 is solved only at
t = 1e-3 (0/10 at every t ≥ 3e-3), N = 25 better at larger t. The portfolio
removes the all-or-nothing failures and has the highest total, but pays on
the N that t = 1e-3 alone solved (21: 6–7/10, 29: 8/10).

Analysis and caution: the hard N were *selected* because lse failed on
seeds 0–9 in B1, and E2/E3 reuse those seeds. Any method that differs from
lse is favoured by that selection (regression to the mean). The 74 vs 67–71
difference is therefore **not** accepted yet. Decision: confirmatory run E5
on fresh seeds (100–119) and all N = 13..40 (including N not used for
selection).

---

## 2026-11-29 — Mission reset: algorithm discovery for arbitrary N

The user reset the objective (relayed by the starting session): the target
is a *general algorithm* for any N ≥ 2, evaluated on radius, gap to the best
known value, time, complexity, escape from local optima, dependence on the
initial configuration, scalability (tens to thousands and beyond) and
generalisation to N not used for tuning. No hard-coded solutions; numerical
results are not claimed optimal; SVG renders are computed from the real
coordinates. Formal certification (P6) and the N = 18 focus (P5) are
de-prioritised; the infrastructure, the baselines (B1, B2) and the
small-N research loop (E2, E3, E5) are reused.

New questions:

* Q1 scalability: what limits N, and can each step be made O(N log N)?
* Q2 at large N, what decides the quality: the polish or the basin?
* Q3 which global stage gives the best basins at large N?
* Q4 can a local (patch) move escape at large N where full restarts are too
  expensive?
* Q5 do the choices tuned on some N carry over to held-out N?

## 2026-11-29 — E6: neighbour lists; polish cost and quality at large N

Bottleneck analysis of the dense pipeline (B2): every LSE evaluation and
every SLP iteration builds all N²/2 inner products, and the LP itself
dominates (HiGHS dual simplex 0.13 s/LP at N = 256, ~8.8 s/LP at N = 1024
measured with `experiments/scaling` probes).

Changes (`src/tammes/sparse.py`, tests in `tests/test_sparse.py`):
KD-tree neighbour lists for `max_dot`, LSE (pairs within 36 t of the max),
overlap penalty, truncated Riesz, and the SLP polish (candidate pairs only;
HiGHS interior point, 4–6× faster per LP than dual simplex at N = 256/1024
with equal or better per-step progress).

**Bug found by the probe (E6.1).** The relative temperature was first scaled
by `1 − max_dot(X0)` of the *start*; a random start at N = 1024 has a minimum
angle of 0.016°, so t ≈ 4·10⁻¹⁰ and the LSE stage did nothing (3.76° after
LSE, all work left to the LP polish, 362 s). Fixed: scale by
`1 − cos θ_FT(N)` (Fejes Tóth bound; an N-generic length scale, not a
solution). After the fix, N = 1024 from a random start: 6.6253° in 31 s
(dense pipeline, same budget class: 6.6245° in 161 s).

**E6.2 polishers from the same sparse-LSE output** (`experiments/scaling/polishers.py`,
random init, seeds 0–2; values in degrees):

| N | spread between seeds | spread between polishers (same seed) | time slp / lse-continuation / feasibility |
| --- | --- | --- | --- |
| 64 | 0.10 | ≤ 0.004 | 0.24 / 0.4–0.6 / 1.0–1.2 s |
| 256 | 0.02 | ≤ 0.001 | 1.6 / 2.8 / 6.4 s |
| 1024 (seed 0) | – | 0.0005 | 29.5 / 11.5 / 21.4 s |

Analysis: at large N the polish does not decide the quality — the basin the
surrogate stage ends in does (Q2). The LP-free LSE continuation polish
(t_rel 1e-2 → 1e-6) is as good as the SLP polish and the only one whose cost
stays O(N log N) per evaluation. Hypothesis **F** (target-angle feasibility by
overlap minimisation, the "quasi-physical" method of circle packing) gives the
same values as the other polishers: it does not escape the basin; rejected as
a polish (kept in `sparse.py` for E9-type experiments).

## 2026-11-29 — E7: global stage at N = 128..1024 (hypothesis G)

Hypothesis G: a low-exponent Riesz energy fixes the global arrangement of
the 12+ disclinations (5-coordinated points) better than the max-min
surrogate; switching to LSE afterwards then lands in better basins at
large N. (At small N, E2 showed that continuation in s collapses diversity;
G is about the large-N regime.)

Setup: `experiments/scaling/global_stage.py`, seeds 0–3, each variant
followed by the same LSE-continuation polish → `results/e7_global_stage.jsonl`,
table by `benchmarks/e7_table.py`. Mean gap to the best known value in degrees
(best of 4 in parentheses); mean time.

| variant | N=128 | N=256 | N=512 | N=1024 | s (N=1024) |
| --- | --- | --- | --- | --- | --- |
| lse t_rel=0.005 | 0.105 (0.077) | 0.086 (0.048) | 0.033 (0.021) | 0.030 (0.024) | 19.8 |
| lse t_rel=0.02 | 0.058 (0.020) | 0.069 (0.054) | 0.035 (0.027) | 0.030 (0.027) | 16.9 |
| lse t_rel=0.05 | 0.032 (0.019) | 0.072 (0.057) | 0.030 (0.021) | 0.027 (0.020) | 16.7 |
| lse t_rel=0.1 | 0.057 (0.019) | 0.061 (0.032) | 0.024 (0.019) | 0.025 (0.022) | 16.4 |
| Riesz s=3 → lse 0.02 | 0.032 (0.024) | 0.064 (0.058) | **0.018 (0.014)** | **0.019 (0.016)** | 18.9 |
| Riesz s=6 → lse 0.02 | 0.043 (0.020) | 0.063 (0.056) | 0.023 (0.013) | 0.020 (0.017) | 18.4 |
| Riesz s=12 → lse 0.02 | 0.060 (0.024) | 0.078 (0.067) | 0.029 (0.027) | 0.026 (0.021) | 17.5 |
| Fibonacci → lse 0.02 | 0.034 | 0.044 | 0.017 | 0.030 (0.022) | 16.0 |

Observation: at N = 512 and 1024 the low-s Riesz stage (s = 3, 6) gives the
smallest gaps; at N = 512 and at N = 1024 every Riesz-3 run beat every
LSE-0.02 run (worst Riesz-3 gap 0.0236 < best LSE-0.02 gap 0.0270 at 512;
0.0241 < 0.0273 at 1024; per-seed values in the JSON). At N ≤ 256
the differences are within the seed spread. Fibonacci initialisation is
nearly deterministic (identical gaps across seeds except N = 1024). The cost
of the Riesz stage is ~10% of the run. Larger LSE temperature also helps
slightly at large N.

Analysis: supports G at N ≥ 512 (4 seeds only — confirmation at N = 2048..8192
with fresh seeds is E7b). Decision: the scalable pipeline
(`optimization/scalable.py`) uses Riesz s = 3 → LSE t_rel = 0.02 → LSE
continuation by default, pending E7b.

## 2026-11-29 — E7b: global stage at N = 2048, 4096, 8192 (fresh seeds 100–102)

No published best-known values exist beyond N = 1024, so the measure is the
angle θ and its ratio to the Fejes Tóth upper bound θ_FT(N).
`results/e7b_global_stage_large.jsonl`. Angles of the three seeds (degrees),
mean θ/θ_FT, mean wall time per run (one core):

| variant | N = 2048 | N = 4096 | N = 8192 |
| --- | --- | --- | --- |
| lse 0.02 | 4.6968–4.7008, 0.9743, 40 s | 3.3316–3.3321, 0.9770, 83 s | 2.3595–2.3611, 0.9787, 170 s |
| lse 0.05 | 4.7019–4.7082, 0.9755 | 3.3339–3.3359, 0.9779 | 2.3625–2.3665, 0.9806 |
| Riesz 3 → lse 0.02 | 4.7053–4.7085, 0.9759, 41 s | 3.3395–3.3420, **0.9795**, 88 s | 2.3652–2.3661, 0.9810, 202 s |
| Riesz 3 → lse 0.05 | 4.7054–4.7092, **0.9760** | 3.3394–3.3412, 0.9794 | 2.3652–2.3663, 0.9811 |
| Riesz 6 → lse 0.02 | 4.7063–4.7081, 0.9759 | 3.3387–3.3399, 0.9792 | 2.3652–2.3675, **0.9812** |
| Fibonacci → lse 0.02 | 4.7040–4.7073, 0.9757 | 3.3317–3.3335, 0.9772 | 2.3655–2.3674, 0.9813 |
| Fibonacci → Riesz 3 → lse 0.02 | 4.7058, 0.9757 | 3.3382–3.3388, 0.9789 | 2.3628–2.3635, 0.9800 |

Observation: at every N every Riesz-stage run is above every LSE-0.02 run
(e.g. N = 4096: worst Riesz 3 3.3395° > best LSE 3.3321°). Between s = 3 and
s = 6, and LSE temperature 0.02 vs 0.05 after Riesz, the differences are
within the seed spread. Fibonacci starts are competitive at 8192 but not at
4096 (N-dependent). Wall time grows roughly as N^1.1–1.2 (2048 → 8192:
40 → 190 s), versus O(N²) memory and >N² time for the dense pipeline.
θ/θ_FT rises slowly with N (0.974 → 0.981), consistent with the hexagonal
limit where θ/θ_FT → 1.

Decision: hypothesis G is **accepted for N ≥ 512** (E7 + E7b: 5 sizes from 512 to 8192, 3–4
seeds each, complete separation from the LSE-only stage at every size ≥ 512).
Default of `solve_any`: Riesz s = 3 → LSE t_rel = 0.02 → LSE continuation.

## 2026-11-29 — E5: confirmation of the temperature portfolio (A2) on fresh seeds

Setup: N = 13..40, seeds 100–119 (not used before), 20 000 sweeps, blind,
methods lse, bh, slsqp, lse t = 3e-3, lse_mix, bh_mix (10 workers) →
`results/p4_round3_confirm_N13-40.json`; table by
`python benchmarks/success_table.py results/p4_round3_confirm_N13-40.json`.
(A first launch failed at once because macOS `seq -s,` leaves a trailing
comma; the CLI now ignores empty list items.)

Successes (record within 1e-6°), split into the N selected for E2/E3
({13, 19, 21, 25, 26, 28, 29, 31}) and the 20 held-out N:

| method | selected /160 | held-out /400 | total /560 | mean s / run |
| --- | --- | --- | --- | --- |
| lse (t = 1e-3) | 129 | 337 | 466 | 2.7 |
| bh | 130 | 339 | 469 | 2.8 |
| lse t = 3e-3 | 133 | 326 | 459 | 4.2 |
| lse_mix | 142 | 360 | 502 | 4.8 |
| bh_mix | 143 | 362 | 505 | 4.9 |
| slsqp | **146** | **380** | **526** | 44.7 |

Per-N failures (successes < 10/20): lse/bh fail at 33 (0–2), 35 (4–5),
39 (0), 25/26/28 (8–13); the portfolio fixes 33 (20/20) and 39 (13–15/20) and
25 (19–20) but not 35 (0–2) and loses on 21 and 34 (bh_mix 15 and 11 vs lse 20
and 16); slsqp fails mostly at 31, 33, 35 (12, 9, 12).

Analysis:

* **A2 accepted** against lse/bh: +36 successes on fresh seeds, and the gain
  holds on the held-out N (+23), so it is not a selection artefact.
* SLSQP has the most successes at equal *sweeps* but is 9× slower in wall
  time (each SLSQP iteration builds a dense Jacobian of all pairs); at equal
  time the portfolio would get ~9× the starts. The fair comparison is by
  time; not run here.
* The methods fail on *different* N (slsqp: 31/33/35; bh_mix: 21/34/35) —
  the same pattern as the temperatures in E3, one level up. Hypothesis
  **A3**: a portfolio over local solvers (LSE temperatures + SLSQP), not
  just temperatures. N = 35 defeats all of them (best 12/20, slsqp).

## 2026-11-29 — E8: generalisation to held-out N (Q5)

Twenty N drawn with a fixed generator (`numpy default_rng(20261129)`) from
41..1000 excluding the tuning sizes {64, 128, 256, 512, 1024}:
78, 193, 250, 258, 272, 301, 380, 426, 479, 539, 562, 626, 704, 761, 773, 787,
849, 857, 891, 947. Seeds 200–202, same variants and polish as E7 →
`results/e8_heldout_N.jsonl`. Mean gap to the best known value (degrees):

| N band (runs) | lse 0.02 | Riesz 3 → lse | Riesz 6 → lse | Fibonacci → lse |
| --- | --- | --- | --- | --- |
| 78–301 (18) | 0.0789 | 0.0626 | **0.0621** | 0.0651 |
| 380–562 (15) | 0.0413 | 0.0348 | **0.0342** | 0.0464 |
| 626–947 (27) | 0.0324 | 0.0242 | **0.0229** | 0.0256 |

Paired by (N, seed), Riesz 3 beats LSE-only in 33 of 42 runs at N ≥ 380 and
in 9 of 18 at N < 380.

Analysis: the E7 conclusion transfers to unseen N: at N ≥ 380 the Riesz
stage lowers the mean gap by 16–30%; below that it is a coin flip per run but
the means still favour it slightly. Riesz s = 6 and s = 3 are equivalent
within noise. Fibonacci starts are worse than random + Riesz in the middle
band. No N-specific tuning was used.

## 2026-11-29 — E9: escape from local optima at large N (hypothesis H, Q4)

Equal wall-clock budgets (60 s at N = 128, 120 s at 256, 240 s at 512), seeds
0–2, all after the same global stage (Riesz 3 → LSE → continuation) →
`results/e9_escape.jsonl`. Gap to the best known value (degrees), mean of 3
seeds; "first" is the first local optimum, the common starting point of the
three hopping variants.

| N | first | patch hop k=30 | patch hop k=100 | global perturbation (all points, σ = 0.15 θ) | restarts (25–32 per run) |
| --- | --- | --- | --- | --- | --- |
| 128 | 0.0286 | **0.0172** | 0.0199 | 0.0225 | 0.0202 |
| 256 | 0.0600 | 0.0291 | **0.0277** | 0.0291 | 0.0520 |
| 512 | 0.0191 | **0.0081** | 0.0122 | 0.0111 | 0.0129 |

Hops per run 68–90; 4–20 % of hops accepted. Best single run: N = 512, seed 2,
patch hop k = 30, gap 0.0029°.

Analysis: every hopping variant improves on the first local optimum
(by 21–54 %; patch hop k = 30 by 40–58 %), so the landscape at large N can be
escaped from locally. Patch
hopping with k = 30 is best or tied at all three N and beats restarts at all
three (restarts are particularly poor at N = 256, which has a hard basin
structure, cf. E7: all variants 0.04–0.08 there). Local perturbation is
better than perturbing all points with a smaller σ at 128 and 512.
Decision: **H accepted** (3 N × 3 seeds; modest sample) and used by
`solve_any`/`tammes solve` when a time budget is given.

## 2026-11-29 — E10: equal *time* comparison at small N (hypothesis A3)

E5 compared methods at equal sweeps, where an SLSQP sweep costs ~9× an LSE
sweep. E10: N = 13..40, seeds 300–309, **5 s wall time per run**, no sweep
cap, 9 workers → `results/e10_equal_time_N13-40.json`. A3 = basin hopping
whose local solver is SLSQP on 20 % of the starts and the LSE temperature
portfolio otherwise (`bh_solver_mix`).

| method | successes /280 | hard N (successes < 6/10) |
| --- | --- | --- |
| bh_mix | **251** | 34 (3), 35 (0), 39 (5) |
| bh_solver_mix (A3) | 250 | 34 (5), 35 (0), 39 (5) |
| lse (t = 1e-3) | 249 | 33 (1), 35 (3), 39 (0) |
| slsqp | 192 | 25, 26, 29, 31, 33, 34, 35, 37, 39, 40 |

Analysis: at equal time the ranking of E5 reverses for SLSQP (most
successes per sweep, fewest per second). With 5 s (≈ 2.4× the E5 budget for
LSE) the LSE-based methods are equal within noise; the portfolio's E5
advantage shrinks to a different set of failures (lse fails 33/39, the
portfolios 34). **A3 rejected** (no gain). N = 35 is unsolved by every method
at this budget (best: lse 3/10), N = 34 and 39 partly — these are the
small-N targets for further work.

## 2026-11-29 — E11: scalability frontier, N = 16 384 and 32 768

`tammes solve --n N --seed 0` (no time budget: global stage + polish only,
one core) → `results/large/solve_n16384.json`, `solve_n32768.json`.

| N | θ (deg) | θ / θ_FT | wall time |
| --- | --- | --- | --- |
| 16 384 | 1.6763358835 | 0.98312 | 589 s |
| 32 768 | 1.1860260701 | 0.98368 | 1166 s |

Time doubles with N (≈ linear, as expected from O(N log N) evaluations and
a near-constant number of L-BFGS iterations); peak memory is dominated by
the neighbour lists (no N × N array anywhere in `solve`). The dense code
needs 8.6 GB for one Gram matrix at N = 32 768.

**Structural observation (the SVG of N = 16 384, rendered from the
coordinates with caps coloured by Delaunay degree).** The configuration is
*polycrystalline*: triangular-lattice grains separated by grain boundaries
made of chains of 5–7 dislocations (535 five- and 497 seven-coordinated
points, whereas topology only forces a net excess of 12). This suggests the
mechanism behind E7/E8: the low-s Riesz stage helps because a long-range
energy coarsens grains; and it suggests hypothesis **I**: start from a single
crystal with exactly 12 disclinations (E12).

Bug found while rendering: the PNG renderer still used the dense
`max_dot` (killed for memory at N = 32 768 without output); fixed to the
neighbour-list version, and the PNG is skipped for N > 5000 (caps of about
one pixel carry no information). Fully visible caps are now drawn as exact
SVG ellipses (the orthographic image of a circle), 3× smaller files.

## 2026-11-29 — E12: single-crystal (icosahedral) start, hypothesis I

Initialiser `icosahedral` (`initialization.py`): the Caspar–Klug geodesic
grid (h, k) with the smallest `10 T + 2 ≥ N` (`T = h² + hk + k²`; exactly 12
five-coordinated points), surplus points deleted uniformly at random
(< 2 % at N = 1024..8192; N = 8192 happens to be a Caspar–Klug number,
T = 819, no deletion), random rotation. Generic in N; it encodes only the
topological fact that a triangulated sphere needs 12 disclinations.
Tests check point counts and the 12 disclinations.

Setup: N = 761, 1024, 1500, 2048, 3000, 4096, 6000, 8192 (1500, 3000, 6000
never used before), seeds 300–302, same polish → `results/e12_icosahedral.jsonl`.
Range of θ over the seeds (degrees):

| N | random → Riesz 3 → lse | icosahedral → lse | icosahedral → Riesz 3 → lse |
| --- | --- | --- | --- |
| 761 | 7.6787–7.6868 | 7.6809–7.6826 | 7.6784–7.6824 |
| 1024 | 6.6314–6.6343 | 6.6314–6.6410 | 6.6324–6.6412 |
| 1500 | 5.4930–5.4964 | 5.4930–5.4994 | 5.4949–5.4962 |
| 2048 | 4.7062–4.7094 | 4.7054–4.7084 | **4.7100–4.7109** |
| 3000 | 3.8926–3.8983 | 3.8979–3.9004 | **3.8984–3.8989** |
| 4096 | 3.3369–3.3389 | 3.3383–3.3402 | **3.3393–3.3407** |
| 6000 | 2.7603–2.7618 | 2.7622–2.7627 | **2.7623–2.7633** |
| 8192 | 2.3638–2.3685 | 2.3679–2.3684 | **2.3690–2.3695** |

Observation: at every N ≥ 2048 every icosahedral→Riesz run is above every
random→Riesz run (5 sizes, 3 seeds each); at N ≤ 1500 the ranges overlap and
at 761 the random start is slightly better. The gain is small (θ/θ_FT
+0.0005 to +0.0013) and the icosahedral runs are also faster (fewer L-BFGS
iterations: 171 vs 234 s at 8192).

**Mechanism (E12b, `experiments/scaling/defects.py 3000 300`, SVGs in
`results/figures/n3000_*`).** The icosahedral start has 20 non-hexagonal
points; after optimisation it has ~200 (116 five-, 80 seven-, 12
eight-coordinated) — about as many as the random start (130/102/8). So the
max-min optimisation *creates* dislocations from a perfect lattice: the
icosahedral lattice is strained (strain grows with N) and dislocations
relieve it, as in the "scars" of large-N Thomson ground states. What differs
is the arrangement: from the icosahedral start the defects form 12 short
scars around the disclinations; from random they form long grain-boundary
loops. The hypothesis "fewer defects = better" is **wrong**; "scars rather
than grain boundaries" is consistent with the data.

Decision: **I accepted for N ≥ 2000** (threshold from this data; the
cross-over between 1500 and 2048 is not resolved). `solve_any` uses the
icosahedral start from N = 2000 on.
