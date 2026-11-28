# Survey: the Tammes problem and how to search for good configurations

Citation keys refer to `REFERENCES.md`. Facts about the literature were read
from the cited URL or DOI on 2026-11-28 unless marked **(memory)**. Statements
about *our* code are measured in `BENCHMARKS.md` and `RESEARCH_LOG.md`; this
file only says what the literature reports.

## 1. Problem and status

Given N ≥ 2, find unit vectors `x_1..x_N ∈ S² ⊂ ℝ³` maximising
`θ(X) = min_{i<j} arccos⟨x_i, x_j⟩`, equivalently minimising
`M(X) = max_{i<j} ⟨x_i, x_j⟩`. `T(N)` denotes the optimum. It is the packing
of N equal spherical caps of angular radius `θ/2` (Tammes 1930 [TA30], pollen
grains); in coding language, `A(3, t)` is the largest code with all inner
products `≤ t`, and `T(N) = arccos(min{t : A(3,t) ≥ N})`.

* **Proven optimal** (theorems): N = 2, 3, 4, 6, 12 [FT43]; 5, 7, 8, 9 [SW51];
  10, 11 [DA86]; 24 [RO61]; 13 [MT12]; 14 [MT15]. N = 15 has a 2026 proof
  ([T15], self-described as AI-generated, with an enumeration used as a
  hypothesis in Lean) which [COHN] and [LIB] accept; we have not checked it.
  N = 16 has an unrefereed conditional claim [T16]. Everything else is open.
* **Best known lower bounds** are explicit configurations, collected by Sloane
  et al. ([SLOANE], N = 4..130) and Cohn ([COHN], N = 7..1024, cosines given as
  rigorous upper bounds rounded to 12 places). They agree for N ≤ 96; [COHN]
  improves [SLOANE] at N = 97, 111, 118, 119, 121, 122, 125, 127 (Lai et al.
  2023 and Cohn 2024). Most entries for N > 130 in [COHN] are 2026 uploads
  (722 rows credited to one contributor), i.e. recent and unpublished.
* **Upper bounds**: Fejes Tóth's bound [FT43] for every N; Robinson's area
  bound [RO61] for N > 12 (still the best on [LIB] for N = 18..30);
  Bachoc–Vallentin three-point SDP [BV08] for N = 13..17; Böröczky–Szabó for
  13..17 [BS03]. For N = 18 LeanGeodesy proves
  `T(18) < arccos(317/500) ≈ 50.65414°` by a Lean-kernel-checked degree-8
  three-point SDP certificate [LG], strictly below Robinson's 50.68095°.
* **N = 18 in numbers**: best known `θ ≈ 49.5566547684°`, cosine the root
  `0.648695832223116529…` of a degree-11 polynomial [TG83, COHN]; earlier
  record 49.55158° (Strohmajer/Kólya 1963, via [LIB]). The gap to the Lean
  upper bound is ≈ 1.0975°. [LIB] holds an exactly checked witness
  `tammes-18-lower-49p55665476.yml` built from [SLOANE]'s coordinates.

Two kinds of claims must not be mixed: a *configuration* certifies a lower
bound `T(N) ≥ θ(X)` by exhibiting `X`; only an argument about *all*
configurations (Fejes Tóth, Robinson, SDP, contact-graph enumeration) gives an
upper bound or optimality. Numerical search can only produce the first kind.

## 2. Structure of optima

* Optima are rigid or nearly rigid: the **contact graph** (pairs at distance
  exactly θ) is planar with faces that are triangles, quadrilaterals or larger;
  points with no contact (**rattlers**) can exist (e.g. N = 19, 20 in the
  tables, by our measurement too) [TG83, MT14].
* Optimal configurations need not be unique (N = 5: a one-parameter family at
  90°; N = 15: two non-isomorphic optima per [T15]).
* The proofs for N = 13, 14 enumerate **irreducible contact graphs** with a
  computer [MT12, MT15, MT14]; this is the main exact technique for small N
  and its cost grows quickly with N (section 5).

## 3. Thomson, Riesz energy and why they are not Tammes

The Riesz s-energy `E_s(X) = Σ_{i<j} |x_i − x_j|^{-s}` (s = 1: Thomson
problem, s → 0: logarithmic energy) is smooth and has been minimised for
thousands of points [SK97, RSZ94, EH91, WU06]. As `s → ∞`, minimisers of
`E_s` converge (in the sense of minimal distance) to best packings [HSa04,
BHS19 (memory for the exact theorem)]; Wikipedia's Thomson article lists
"α = ∞, the Tammes problem" [WIKI-T]. For **finite s the minimisers are in
general not Tammes optima**: energy rewards all short distances, not only the
shortest. N = 5 is a weak illustration (the Thomson optimum, the triangular
bipyramid [WIKI-T], happens to be one of the 90° Tammes optima, but it is
not the generic member of the Tammes family); measured differences at other N
are in `RESEARCH_LOG.md`. Universal optima (Cohn–Kumar [CKu07]) minimise every
completely monotone energy at once and are therefore also optimal packings,
but in S² they are only N = 2, 3, 4, 6, 12.

Practical consequence: Riesz minimisers are good *starting points*; the
final objective must be the max inner product itself.

## 4. Numerical methods

Columns: original reference; public implementations; cost of one step; N for
which it has been used in the literature; reported performance; failure modes.
"Sweep" means one evaluation over all `N(N−1)/2` pairs, O(N²).

| Method | Reference | Implementations | Cost per step | N used | Reported performance | Failure modes |
| --- | --- | --- | --- | --- | --- | --- |
| Epigraph NLP + SQP (`min t, t ≥ ⟨x_i,x_j⟩, ‖x_i‖=1`) | Kraft SLSQP [KR88]; applied to Tammes by Hars [HA20] | SciPy `SLSQP`, NLopt `LD_SLSQP` | dense QP, O((3N)³ + N²·3N) | up to 60 (Hars), 100 (companion) | Hars: SLSQP best of MMA/CCSAQ/SLSQP; 9–10 digits | O(N²) constraints; dense linear algebra; stalls at non-smooth points far from optimum; needs many random restarts |
| Sequential LP with trust region | classical SLP; the max-min structure makes the local problem an LP | SciPy `linprog` (HiGHS) | sparse LP on contact candidates | – | converges to vertex solutions (rigid optima) fast | small steps where the contact set is degenerate; LP size grows with candidate pairs |
| LogSumExp smoothing (`t log Σ exp(⟨x_i,x_j⟩/t)`) | entropic / Nesterov smoothing [NES05 (memory)] | – (few lines) | O(N²) value + gradient | – | error `≤ t log(N(N−1)/2)`; small t needed for precision | ill-conditioned at small t; fixed t gives the optimum of a different problem |
| Riesz s-energy minimisation | [SK97, HSa04] | Thomson codes, `tf_thomson_charges` | O(N²) | to 10⁴+ for Thomson | good global distribution; not Tammes optimal for finite s | large s overflows unless computed in log domain; many near-degenerate minima |
| Riemannian gradient / quasi-Newton on `(S²)^N` | Absil–Mahony–Sepulchre [AMS08] | Pymanopt [PYMANOPT] | O(N²) per gradient | generic | standard convergence theory for smooth objectives | needs smooth surrogate; plain gradient descent converges slowly (see BENCHMARKS) |
| Multi-start | folklore; [HA20] | any | (#starts) × local | all | effective for small N; basin hit rate drops with N | wastes effort re-finding the same basins |
| Basin hopping | Wales–Doye [WD97]; Thomson: [WU06, WMA09] | SciPy `basinhopping`, GMIN | local solve per hop | Thomson up to hundreds | standard for cluster/Thomson global minima | step size and temperature tuning; symmetric duplicates |
| Simulated annealing | Kirkpatrick et al. [KGV83]; Thomson: Xiang et al. 1997 via [SCIPY] | SciPy `dual_annealing` | O(N) per single-point move | small–medium | robust, slow; low precision without a local polish | cooling schedule; precision limited by final temperature |
| Iterated dynamic neighbourhood search | Lai et al. [LAI23] | XiangjingLai/Tammes-problem (binary) | local NLP on neighbour pairs | 205 instances, N ≤ 200+ | improved 42 records, matched 116, missed 5 | not reproducible from source (executable only) |
| Deterministic global optimisation (spatial B&B) | Kuznetsov–Sahinidis [KS26] | thomson-tammes | exponential | small N | certified global optima for small N | exponential growth; not for N ≳ dozens **(details: see paper)** |

Cost model note: SciPy's SLSQP solves dense least-squares subproblems, so the
honest all-pairs SLSQP baseline is only practical up to N ≈ 64 (measured in
`BENCHMARKS.md`).

## 5. Exact and guaranteed methods (summary; details in `GLOBAL_OPTIMIZATION.md`)

| Method | What it can certify | Practical reach |
| --- | --- | --- |
| Exact / interval arithmetic on a given configuration [MO66] | lower bound `T(N) ≥ θ` (and local optimality with second-order or rigidity checks) | any N; cost O(N²) exact products |
| Delsarte LP [DGS77], Boyvalenkov et al. [BDB96] | upper bounds for all N | cheap, weak in dimension 3 for these N |
| Three-point SDP [BV08] (and k-point [dLMOV22]) | upper bounds; LeanGeodesy N = 18 [LG] | degree ~8–16; exact rounding is the hard part |
| Lasserre moment–SOS [LA01, PA03] | global optimum in the limit of the hierarchy | 3N variables; relaxations explode beyond very small N |
| Contact-graph enumeration [MT12, MT15, MT14] | optimality | done for N = 13, 14 (15 claimed); enumeration cost grows super-exponentially |
| Spatial branch and bound [KS26] | global optimality | small N |
| Quantifier elimination / CAD [CO75] | everything in principle (first-order theory of reals) | doubly exponential; hopeless beyond toy N |

No method is known that solves the Tammes problem exactly for arbitrary N in
reasonable time; this project does not claim one.

## 6. What this suggests for our search

* Use smooth surrogates (LSE, Riesz) only to *reach* basins, then optimise
  the true max-min objective with an active-set / LP polish, and judge by the
  true objective over all pairs.
* The known N = 18 record has survived since 1983 [TG83] despite large public
  searches ([SLOANE], [LAI23] matched rather than improved most small N). A
  numerical improvement at N = 18 is a priori unlikely; the realistic research
  value is in (a) reproducible, quantified search performance, (b) a census
  of local optima, and (c) exact certificates.
* Certificates in rational directions `v_i / ‖v_i‖` are the format used both by
  [LIB] (`format: vectors`) and by LeanGeodesy's covering checker [LG].
