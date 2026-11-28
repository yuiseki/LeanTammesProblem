# Certificates of lower bounds

A lower bound `T(N) ≥ θ₀` is proved by exhibiting N points with all pairwise
angles `≥ θ₀`. Floating-point output of an optimiser is *not* such a proof:
the coordinates are not exactly unit vectors and the inner products are
rounded. This document describes how a numerical result becomes an exact,
independently checkable statement, and how LeanGeodesy could import it.

## 1. Format `tammes-cert/1`

```json
{"schema": "tammes-cert/1",
 "n": 18,
 "vectors": [[326402005284, 513603276883, -915750634472], ...],
 "cos_bound": {"num": 129739166444743, "den": 200000000000000},
 "angle_deg_lower": "49.556654766"}
```

* `vectors`: N nonzero **integer** vectors `v_i`; the points are
  `x_i = v_i / ‖v_i‖`, so no irrational coordinates are needed (same idea as
  `Realizes` / `ratConfig` in LeanGeodesy `Spherical/CoveringCert.lean`, and
  as `format: vectors` in Leaps in Bounds).
* `cos_bound = p/q`: the claim is `⟨x_i, x_j⟩ ≤ p/q` for all `i < j`, i.e. an
  `(N, p/q)` spherical code, i.e. `θ_min ≥ arccos(p/q)`.
* `angle_deg_lower = D` (optional): the claim `arccos(p/q) ≥ D` degrees.

## 2. The verifier and the trust boundary

`src/tammes/certificates/verify.py` is the only trusted Python component.

* It imports only the standard library (`json`, `sys`, `fractions`); a test
  (`tests/test_certificates.py::test_verifier_is_stdlib_only`) fails if it
  imports NumPy, SciPy, any `tammes` module, or calls `float(`.
* It can be copied out of the repository and run alone:
  `python3 verify.py cert.json`.
* Pair test without square roots, with `s = ⟨v_i, v_j⟩` (exact integers):
  * `p ≥ 0`: accept iff `s ≤ 0` or `s² q² ≤ p² ‖v_i‖² ‖v_j‖²`;
  * `p < 0`: accept iff `s < 0` and `s² q² ≥ p² ‖v_i‖² ‖v_j‖²`.
* Angle test: `arccos(p/q) ≥ D` iff `p/q ≤ cos(Dπ/180)`. It computes a rational
  upper bound `π⁺` of π from Machin's formula with alternating-series error
  terms, and a rational lower bound of `cos(Dπ⁺/180)` from the cosine series
  truncated after a negative term (valid for arguments ≤ 4, where the terms
  decrease); `cos` is decreasing on `[0, π]`, so the test is sound. An exact
  boundary value (e.g. `D = 90` for the octahedron) cannot be decided by
  enclosures and is rejected — conservative, never unsound.

Untrusted producers: the optimiser, `rationalize.py` (rounds `2^40 x_i` to
integers and picks `p/q` just above the exact maximal cosine of the rounded
vectors, computed with `Fraction`), and `lean_export.py`. A bug in any of them
can only make the verifier reject.

Tests: octahedron and tetrahedron (including negative `p`), round trip of a
blind N = 13 result, and mutations (duplicate point, too-strong `p/q`, too-large
`D`) that must be rejected.

## 3. Loss from rounding

With 40-bit integer coordinates the rounded configuration's maximal cosine
differs from the float one by ~1e-12, and `p/q` is rounded up at 15 decimal
digits. For N = 18 (blind basin-hopping run, seed 42):

| quantity | value |
| --- | --- |
| float `max_dot` of the optimiser output | 0.648695832223120 |
| algebraic record [COHN] | 0.648695832223116529… |
| certified `p/q` | 129739166444743 / 200000000000000 = 0.648695832223715 |
| certified angle | `θ_min ≥ 49.556654766°` (verified exactly, incl. the π/cos enclosure) |

So the certificate proves `T(18) ≥ 49.556654766°`, the same bound as the
Leaps in Bounds witness `tammes-18-lower-49p55665476` (which was built from
Sloane's coordinates; ours was found blind, see `RESEARCH_LOG.md`). It does
**not** prove the exact algebraic value; that would need the minimal
polynomial and exact algebraic arithmetic (section 6).

Reproduce:

```bash
tammes optimize --n 18 --seed 42 --method bh --max-sweeps 20000 --out results/n18.json
tammes certify results/n18.json --lean results/n18_cert.lean
python3 src/tammes/certificates/verify.py results/n18.cert.json
```

## 4. Lean

### 4a. Checked now: a standalone kernel check

`lean_export.to_lean_standalone` writes a core-Lean file (no Mathlib) with the
integer vectors, `p`, `q`, the same square-root-free `pairOK` test and

```lean
theorem pairs_ok : allPairs pairOK V = true := by decide
```

`results/n18_cert_standalone.lean` is accepted by Lean 4.34.0 (the
LeanGeodesy toolchain) in about 12 s with plain `decide` (kernel reduction,
no `native_decide`). A copy with `p` decreased (a claim slightly stronger than
true) is rejected: "Tactic `decide` proved that the proposition … is false".
This proves only the integer arithmetic statement.

### 4b. Proposed: connecting to `IsSphericalCode` (not done; LeanGeodesy is read-only here)

LeanGeodesy has `UnitSphere`, `IsSphericalCode p t` (`Spherical/Packing.lean`)
and, for covering, `Q3 = ℚ × ℚ × ℚ`, `ratConfig q hq` and a decide-based
checker with a soundness theorem (`Spherical/CoveringCert.lean`). The missing
piece is a soundness lemma of the form

```lean
theorem isSphericalCode_ratConfig_of_check
    (q : Fin n → Q3) (hq : ∀ i, nrm2 (q i) ≠ 0) (c : ℚ)
    (h : checkCode q c = true) :
    IsSphericalCode (ratConfig q hq) (c : ℝ)
```

where `checkCode` is the pair test above. Its proof: for `s ≤ 0 ≤ c` trivial;
otherwise `s² ≤ c² ‖q_i‖² ‖q_j‖²` with `s > 0`, `c ≥ 0` gives
`s ≤ c ‖q_i‖ ‖q_j‖` by monotonicity of `√`, and dividing by the norms gives
`⟨x_i, x_j⟩ ≤ c`. Then `tammes_18_lower : ∃ p : Fin 18 → UnitSphere,
IsSeparated p (arccos (p/q))` follows, and the decimal bound needs
`arccos(p/q) ≥ D`, which LeanGeodesy already does for `317/500` with Taylor
bounds in `Tammes18BV8.lean`. Together with `tammes_18_strict_upper_317_500`
this would give a two-sided, fully formal statement

`49.556654766° ≤ T(18) < 50.65414426°`.

The integer list (18 × 3 numbers of 40 bits, 153 pairs) is small; the
standalone check above suggests the kernel cost is seconds.

## 5. Floating-point artefacts

An apparent improvement must survive three checks before it is reported:

1. recompute `max_dot` over all pairs from the saved coordinates (not from an
   optimiser's internal value);
2. produce a `tammes-cert/1` certificate and verify it exactly;
3. compare the certified `p/q` with the record's cosine as rationals — the
   record from [COHN] is itself a rigorous upper bound rounded *up* at 12
   decimals, so a genuine improvement must give `p/q < cos_record − 10⁻¹²`
   with margin, not a difference in the 13th digit.

## 6. Exact optimal values (not done)

Certifying that a configuration attains the *exact* best-known value (e.g.
the degree-11 algebraic cosine for N = 18) requires exact algebraic
arithmetic: solve the contact equations symbolically or verify an isolating
interval of the minimal polynomial and check the contact graph's equations in
`ℚ(α)`. This is outside the scope so far; LeanGeodesy's `Jucovic9.lean` is an
example of the effort that takes for one configuration.
