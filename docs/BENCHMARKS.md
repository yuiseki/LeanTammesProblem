# Benchmarks

All numbers are measured by the scripts named here; raw per-run data
(including every final configuration) is in the JSON files under `results/`.
All runs are **blind**: random initial points, no known coordinates read.
Machine: Apple silicon, 14 cores, runs distributed over worker processes
with BLAS threads = 1 (times are per run, wall clock, and include some
contention from parallel runs).

Definitions: *success* = final `θ ≥ best known − 1e-6°` (best known from
Cohn's table, `src/tammes/data/best_known_dim3.csv`); *p_hit/local* = fraction
of the individual local solves within a run that reached the best known value
(a basin-hit rate); *sweeps→best* = sweeps used when the best known value was
first reached. Gaps of ~1e-11° are the 10-decimal rounding of the reference
table, not real differences.

## B1. N = 2..32, six baselines, equal budget (20 000 sweeps, 10 seeds)

Command: `benchmarks/run_baselines.sh` (first part) → `results/bench_small_N2-32.json`.
Every method gets the same SLP polish after its surrogate stage (SA: once at the end).

Summary over N = 2..32 except 11 (N = 11 had no reference value in this run;
the table entry was added afterwards, see `RESEARCH_LOG.md` E0.5):

| method | N with 10/10 successes | N where the best of 10 runs reaches the record | mean time per run |
| --- | --- | --- | --- |
| `lse` multistart (t = 1e-3) | 27 / 30 | 30 / 30 | 2.9 s |
| `riesz` multistart (s = 12) | 22 / 30 | 22 / 30 | 7.2 s |
| `slsqp` multistart (all pairs) | 28 / 30 | 30 / 30 | 16.2 s |
| `rgd` multistart (t = 1e-3) | 11 / 30 | 24 / 30 | 0.4 s |
| `bh` basin hopping (LSE local) | 27 / 30 | 30 / 30 | 3.0 s |
| `sa` simulated annealing | 14 / 30 | 25 / 30 | 3.3 s |

Observations (numerical, this budget only):

* Known optima N = 2–10, 12–14, 24 (proven) are reproduced blind by `lse`,
  `slsqp` and `bh` in every seed; N = 15 (claimed proven) too.
* The best known values for every open N in 16..32 are matched by at least one
  run of `lse`, `slsqp` and `bh`; none is exceeded.
* `riesz` (s = 12) is **bimodal**: for each N either every start ends at the
  record (p_hit ≈ 1, fastest method) or none does (N = 10, 13, 19, 21, 26, 28,
  29, 31; std ≈ 1e-13, i.e. all starts reach the same s = 12 minimiser, whose
  polished max-min configuration is a non-record local optimum). Numerical
  evidence that Riesz minimisers are not Tammes optima.
* `rgd` uses the whole budget on one or two slow descents (fixed temperature,
  first-order); low success. `sa` reaches the record only when the annealed
  state lands in the right basin; low precision is fixed by the final polish.
* The sweep budget does not equalise time: LP polish steps and SLSQP's dense
  QPs cost more than a gradient sweep (slsqp is 5× slower per run than lse).
* Hardest N for basin hitting (lse p_hit/local): 25 (0.026), 28 (0.033), 26
  (0.041), 13 (0.071), 15 (0.115), 29 (0.130). These are the P4 testbed.

Grid (cell = success rate / p_hit per local solve / median sweeps→best /
median seconds→best (not recorded in B1) / gap of best run in degrees):

| N | lse | riesz | slsqp | rgd | bh | sa |
|---|---|---|---|---|---|---|
| 2 | 1.0 / 0.999 / 50 / -s / 0.0e+00 | 1.0 / 1.000 / 50 / -s / 0.0e+00 | 1.0 / 0.990 / 56 / -s / 0.0e+00 | 1.0 / 0.770 / 5036 / -s / 0.0e+00 | 1.0 / 1.000 / 50 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 3.8e-06 |
| 3 | 1.0 / 0.998 / 88 / -s / 1.4e-14 | 1.0 / 0.999 / 75 / -s / 1.4e-14 | 1.0 / 0.999 / 52 / -s / 0.0e+00 | 1.0 / 1.000 / 10092 / -s / 1.8e-13 | 1.0 / 0.999 / 88 / -s / 1.4e-14 | 1.0 / 1.000 / 18071 / -s / 2.1e-13 |
| 4 | 1.0 / 0.997 / 145 / -s / 9.9e-14 | 1.0 / 1.000 / 82 / -s / 9.9e-14 | 1.0 / 0.999 / 50 / -s / 1.4e-14 | 1.0 / 1.000 / 10088 / -s / 2.8e-13 | 1.0 / 0.997 / 145 / -s / 8.5e-14 | 1.0 / 1.000 / 18095 / -s / 2.1e-13 |
| 5 | 1.0 / 0.990 / 258 / -s / 0.0e+00 | 1.0 / 0.998 / 100 / -s / 4.3e-14 | 1.0 / 0.999 / 50 / -s / 1.4e-14 | 1.0 / 0.500 / 10099 / -s / 7.1e-14 | 1.0 / 0.990 / 258 / -s / 4.3e-14 | 1.0 / 1.000 / 18091 / -s / 7.1e-14 |
| 6 | 1.0 / 0.993 / 236 / -s / 1.3e-13 | 1.0 / 0.999 / 100 / -s / 1.3e-13 | 1.0 / 0.999 / 54 / -s / 0.0e+00 | 1.0 / 0.975 / 10087 / -s / 4.4e-13 | 1.0 / 0.992 / 236 / -s / 7.1e-14 | 1.0 / 1.000 / 18095 / -s / 4.4e-13 |
| 7 | 1.0 / 0.988 / 296 / -s / 0.0e+00 | 1.0 / 0.997 / 145 / -s / 0.0e+00 | 1.0 / 0.999 / 56 / -s / 0.0e+00 | 1.0 / 0.600 / 10124 / -s / 0.0e+00 | 1.0 / 0.987 / 296 / -s / 0.0e+00 | 1.0 / 1.000 / 18095 / -s / 0.0e+00 |
| 8 | 1.0 / 0.983 / 376 / -s / 0.0e+00 | 1.0 / 0.996 / 148 / -s / 0.0e+00 | 1.0 / 0.999 / 60 / -s / 0.0e+00 | 1.0 / 0.658 / 9889 / -s / 0.0e+00 | 1.0 / 0.989 / 376 / -s / 0.0e+00 | 1.0 / 1.000 / 18095 / -s / 0.0e+00 |
| 9 | 1.0 / 0.983 / 390 / -s / 0.0e+00 | 1.0 / 0.995 / 150 / -s / 0.0e+00 | 1.0 / 0.999 / 62 / -s / 0.0e+00 | 1.0 / 0.725 / 5692 / -s / 0.0e+00 | 1.0 / 0.980 / 390 / -s / 0.0e+00 | 1.0 / 1.000 / 18095 / -s / 0.0e+00 |
| 10 | 1.0 / 0.726 / 516 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 6.1e-02 | 1.0 / 0.555 / 60 / -s / 0.0e+00 | 0.7 / 0.300 / 10113 / -s / 0.0e+00 | 1.0 / 0.717 / 516 / -s / 0.0e+00 | 0.9 / 0.900 / 18091 / -s / 0.0e+00 |
| 11 | - / - / - / -s / - | - / - / - / -s / - | - / - / - / -s / - | - / - / - / -s / - | - / - / - / -s / - | - / - / - / -s / - |
| 12 | 1.0 / 0.977 / 435 / -s / 0.0e+00 | 1.0 / 0.998 / 119 / -s / 0.0e+00 | 1.0 / 0.981 / 64 / -s / 0.0e+00 | 1.0 / 0.755 / 6539 / -s / 0.0e+00 | 1.0 / 0.974 / 435 / -s / 0.0e+00 | 1.0 / 1.000 / 18091 / -s / 0.0e+00 |
| 13 | 1.0 / 0.071 / 5204 / -s / 2.2e-11 | 0.0 / 0.000 / - / -s / 5.6e-01 | 1.0 / 0.055 / 580 / -s / 2.2e-11 | 0.0 / 0.000 / - / -s / 1.0e-02 | 1.0 / 0.075 / 7242 / -s / 2.2e-11 | 0.2 / 0.200 / 18095 / -s / 2.2e-11 |
| 14 | 1.0 / 0.487 / 650 / -s / 0.0e+00 | 1.0 / 0.768 / 188 / -s / 0.0e+00 | 1.0 / 0.446 / 72 / -s / 0.0e+00 | 0.3 / 0.117 / 10095 / -s / 0.0e+00 | 1.0 / 0.490 / 650 / -s / 0.0e+00 | 0.7 / 0.700 / 18089 / -s / 0.0e+00 |
| 15 | 1.0 / 0.115 / 3989 / -s / 0.0e+00 | 1.0 / 0.994 / 173 / -s / 0.0e+00 | 1.0 / 0.105 / 603 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 5.2e-03 | 1.0 / 0.100 / 4384 / -s / 0.0e+00 | 0.2 / 0.200 / 18092 / -s / 0.0e+00 |
| 16 | 1.0 / 0.483 / 1492 / -s / 0.0e+00 | 1.0 / 0.598 / 214 / -s / 0.0e+00 | 1.0 / 0.327 / 276 / -s / 0.0e+00 | 0.4 / 0.200 / 8523 / -s / 0.0e+00 | 1.0 / 0.500 / 1142 / -s / 0.0e+00 | 0.9 / 0.900 / 18095 / -s / 0.0e+00 |
| 17 | 1.0 / 0.889 / 656 / -s / 0.0e+00 | 1.0 / 0.994 / 179 / -s / 0.0e+00 | 1.0 / 0.879 / 81 / -s / 0.0e+00 | 0.9 / 0.517 / 10102 / -s / 0.0e+00 | 1.0 / 0.906 / 656 / -s / 0.0e+00 | 1.0 / 1.000 / 18095 / -s / 0.0e+00 |
| 18 | 1.0 / 0.578 / 864 / -s / 0.0e+00 | 1.0 / 0.994 / 182 / -s / 0.0e+00 | 1.0 / 0.534 / 186 / -s / 0.0e+00 | 0.6 / 0.267 / 10097 / -s / 0.0e+00 | 1.0 / 0.600 / 864 / -s / 0.0e+00 | 1.0 / 1.000 / 18095 / -s / 0.0e+00 |
| 19 | 1.0 / 0.244 / 1405 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 3.3e-01 | 1.0 / 0.206 / 172 / -s / 0.0e+00 | 0.2 / 0.100 / 10093 / -s / 0.0e+00 | 1.0 / 0.280 / 1422 / -s / 0.0e+00 | 0.2 / 0.200 / 18091 / -s / 0.0e+00 |
| 20 | 1.0 / 0.966 / 622 / -s / 0.0e+00 | 1.0 / 0.995 / 178 / -s / 0.0e+00 | 1.0 / 0.944 / 80 / -s / 0.0e+00 | 1.0 / 0.583 / 10106 / -s / 0.0e+00 | 1.0 / 0.964 / 622 / -s / 0.0e+00 | 1.0 / 1.000 / 18093 / -s / 0.0e+00 |
| 21 | 1.0 / 0.253 / 2986 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 2.4e-02 | 1.0 / 0.098 / 740 / -s / 0.0e+00 | 0.2 / 0.100 / 10099 / -s / 0.0e+00 | 1.0 / 0.272 / 2268 / -s / 0.0e+00 | 0.1 / 0.100 / 18091 / -s / 0.0e+00 |
| 22 | 1.0 / 0.480 / 1021 / -s / 0.0e+00 | 1.0 / 0.967 / 208 / -s / 0.0e+00 | 1.0 / 0.331 / 174 / -s / 0.0e+00 | 0.1 / 0.050 / 10114 / -s / 0.0e+00 | 1.0 / 0.503 / 1084 / -s / 0.0e+00 | 0.5 / 0.500 / 18095 / -s / 0.0e+00 |
| 23 | 1.0 / 0.778 / 640 / -s / 0.0e+00 | 1.0 / 0.732 / 279 / -s / 0.0e+00 | 1.0 / 0.639 / 152 / -s / 0.0e+00 | 0.6 / 0.350 / 10102 / -s / 0.0e+00 | 1.0 / 0.773 / 640 / -s / 0.0e+00 | 1.0 / 1.000 / 18091 / -s / 0.0e+00 |
| 24 | 1.0 / 0.856 / 557 / -s / 0.0e+00 | 1.0 / 0.993 / 180 / -s / 0.0e+00 | 1.0 / 0.819 / 89 / -s / 0.0e+00 | 1.0 / 0.617 / 10092 / -s / 0.0e+00 | 1.0 / 0.847 / 557 / -s / 0.0e+00 | 1.0 / 1.000 / 18089 / -s / 0.0e+00 |
| 25 | 0.5 / 0.026 / 14298 / -s / 0.0e+00 | 1.0 / 0.990 / 234 / -s / 0.0e+00 | 0.6 / 0.005 / 8324 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 9.4e-03 | 0.4 / 0.019 / 7989 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 4.6e-03 |
| 26 | 0.7 / 0.041 / 10797 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 1.9e-01 | 1.0 / 0.025 / 2246 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 2.9e-03 | 0.9 / 0.049 / 5732 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 2.9e-03 |
| 27 | 1.0 / 0.350 / 2316 / -s / 0.0e+00 | 1.0 / 0.162 / 782 / -s / 0.0e+00 | 1.0 / 0.369 / 272 / -s / 0.0e+00 | 0.2 / 0.100 / 10112 / -s / 0.0e+00 | 1.0 / 0.336 / 1894 / -s / 0.0e+00 | 0.4 / 0.400 / 18097 / -s / 0.0e+00 |
| 28 | 0.6 / 0.033 / 7468 / -s / 1.6e-11 | 0.0 / 0.000 / - / -s / 2.2e-01 | 1.0 / 0.029 / 2976 / -s / 1.5e-11 | 0.0 / 0.000 / - / -s / 3.3e-02 | 0.4 / 0.030 / 5541 / -s / 1.6e-11 | 0.0 / 0.000 / - / -s / 1.7e-02 |
| 29 | 1.0 / 0.130 / 6348 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 1.1e-01 | 1.0 / 0.024 / 9774 / -s / 0.0e+00 | 0.1 / 0.050 / 10102 / -s / 0.0e+00 | 1.0 / 0.096 / 4892 / -s / 0.0e+00 | 0.1 / 0.100 / 18091 / -s / 0.0e+00 |
| 30 | 1.0 / 0.745 / 666 / -s / 3.3e-11 | 1.0 / 0.989 / 236 / -s / 3.3e-11 | 1.0 / 0.617 / 218 / -s / 3.2e-11 | 0.7 / 0.333 / 10099 / -s / 3.6e-11 | 1.0 / 0.770 / 666 / -s / 3.4e-11 | 1.0 / 1.000 / 18089 / -s / 3.5e-11 |
| 31 | 1.0 / 0.328 / 3091 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 1.4e-01 | 0.5 / 0.004 / 3980 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 8.4e-05 | 1.0 / 0.305 / 1823 / -s / 0.0e+00 | 0.0 / 0.000 / - / -s / 5.0e-04 |
| 32 | 1.0 / 0.538 / 677 / -s / 0.0e+00 | 1.0 / 0.324 / 830 / -s / 0.0e+00 | 1.0 / 0.518 / 158 / -s / 0.0e+00 | 0.5 / 0.233 / 10096 / -s / 0.0e+00 | 1.0 / 0.510 / 677 / -s / 0.0e+00 | 0.6 / 0.600 / 18089 / -s / 0.0e+00 |

## B2. Scalability, N = 64..1024

Commands: `benchmarks/run_baselines.sh` (second and third part).
N = 64–256: 3 seeds, 20 000 sweeps, cap 600 s per run. N = 512, 1024: 2 seeds,
5 000 sweeps, cap 900 s. Reference: Cohn's table (N = 256, 512, 1024 entries
are 2026 uploads credited to V. Borisov).

| N | method | best θ (deg) | median | best known | gap of best | time/run (s) |
| --- | --- | --- | --- | --- | --- | --- |
| 64 | bh | 26.2350433 | 26.2350433 | 26.2350433 | 0 (2/3 runs) | 5.0 |
| 64 | lse | 26.2320722 | 26.2312441 | 26.2350433 | 3.0e-3 | 4.9 |
| 64 | riesz | 26.1397670 | 26.1397670 | 26.2350433 | 9.5e-2 | 11.8 |
| 128 | bh | 18.6147029 | 18.6147029 | 18.6349726 | 2.0e-2 | 13.7 |
| 128 | lse | 18.6147029 | 18.6004625 | 18.6349726 | 2.0e-2 | 14.1 |
| 128 | riesz | 18.6221852 | 18.6144614 | 18.6349726 | 1.3e-2 | 31.3 |
| 256 | bh | 13.1919693 | 13.1891349 | 13.2400125 | 4.8e-2 | 71.8 |
| 256 | lse | 13.1970876 | 13.1932698 | 13.2400125 | 4.3e-2 | 69.5 |
| 256 | riesz | 13.2126412 | 13.1890950 | 13.2400125 | 2.7e-2 | 133.5 |
| 512 | lse | 9.3458335 | 9.3454690 | 9.3701062 | 2.4e-2 | 136.5 |
| 512 | riesz | 9.3429513 | 9.3415434 | 9.3701062 | 2.7e-2 | 176.2 |
| 1024 | lse | 6.6326506 | 6.6302443 | 6.6552476 | 2.3e-2 | 854.8 |
| 1024 | riesz | 6.6346620 | 6.6344350 | 6.6552476 | 2.1e-2 | 654.7 |

Observations: the record is reached blind up to N = 64 (basin hopping, 2 of
3 runs); from N = 128 on all baselines stay 0.01–0.05° below the best known
values at these budgets. Time grows faster than the O(N²) sweep cost because
the LP polish dominates (N = 1024: ~10–15 min per run for a handful of local
solves). Large N is not solved by these baselines; it needs either far larger
budgets or a cheaper polish (neighbour-list LP, sparse active sets).

## B3. Scalable any-N pipeline (`tammes solve`), N = 64..32 768

Neighbour-list implementation (`src/tammes/sparse.py`,
`src/tammes/optimization/scalable.py`); one core per run; blind. Details and
per-seed values in `RESEARCH_LOG.md` E6–E12. Gap = best known − θ (Cohn's
table, available up to N = 1024); beyond that θ/θ_FT (Fejes Tóth bound).

Single pass (global stage + polish, no hopping), mean over seeds:

| N | pipeline | gap (deg) or θ/θ_FT | time / run | source |
| --- | --- | --- | --- | --- |
| 512 | random → Riesz 3 → LSE → continuation | 0.018 | 8 s | E7 |
| 1024 | same | 0.019 | 19 s | E7 |
| 626–947 (12 held-out N) | same | 0.024 | – | E8 |
| 2048 | icosahedral → Riesz 3 → LSE → continuation | θ/θ_FT 0.9766 | 42 s | E12 |
| 4096 | same | 0.9794 | 102 s | E12 |
| 8192 | same | 0.9825 | 171 s | E12 |
| 16 384 | random → Riesz 3 → … (before E12) | 0.9831 | 589 s | E11 |
| 32 768 | same | 0.9837 | 1166 s | E11 |

Dense pipeline for comparison (B2): N = 1024 gap 0.021–0.023 in 650–850 s.

With patch hopping at equal time (E9; 60/120/240 s): N = 128 gap 0.017,
N = 256 0.029, N = 512 0.008 (best run 0.0029).

Complexity: every evaluation is O(N log N) (KD-tree neighbour lists); the
number of L-BFGS iterations is roughly constant, so wall time grows about
linearly (2048 → 8192: ×4.1; 16 384 → 32 768: ×2.0). No N × N array is
formed anywhere in `tammes solve`.
