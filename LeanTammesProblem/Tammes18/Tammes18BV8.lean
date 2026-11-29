module

public import LeanTammesProblem.Tammes18.Tammes18BV8Q34
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Certified Degree-8 Three-Point SDP Upper Bound for Tammes `N = 18` on `S²`

We prove unconditionally in the Lean 4 kernel that no spherical code of size `18`
on `S²` can have maximum pairwise inner product `≤ 317 / 500 = 0.634`, i.e.,

```
A(3, 317/500) ≤ 17
```

Equivalently, every `18`-point configuration on `S²` has minimum geodesic separation
strictly less than `arccos (317 / 500) ≈ 50.65414° < 50.655°`.

This strictly improves the best previously known upper bound due to R. M. Robinson
(1961, Theorem Ba, Section 9.1), which gives `T(18) ≤ 50.68095°`. We also prove
directly in Lean that `a = arccos (317 / 500)` strictly satisfies Robinson's
Theorem Ba inequality `4 · 18 · Δ(a) + (2 · 18 - 12) · Δ*(a) < 12π`.

The proof uses a Chebyshev-basis degree-8 Bachoc–Vallentin three-point SDP certificate
with two-point Legendre terms `P₁..P₁₆` and 7 reduced `S₃`-symmetric SOS blocks,
checked purely by `decide` in the Lean 4 kernel (no `native_decide`, no custom axioms).
-/

@[expose] public section

namespace LeanTammesProblem.Tammes18

set_option maxRecDepth 400000
set_option maxHeartbeats 2400000

private theorem t18b8_eq2 : tammes18BV8Cert.checkEq2 = true := by decide


set_option maxHeartbeats 2400000 in
private theorem t18b8_eq3 :
    (sym3Canon (poly3Scale (-((tammes18BV8Cert.sDen : ℤ) * (tammes18BV8Cert.dS : ℤ))) tammes18BV8Cert.polyG3) ==
      sym3Canon (poly3Scale (tammes18BV8Cert.dK : ℤ) tammes18BV8Cert.polyRHS3Canon)) = true := by
  unfold BVCert8.polyRHS3Canon
  dsimp only
  rw [t18b8_q0, t18b8_q1, t18b8_q2, t18b8_q3, t18b8_q4, t18b8_q5, t18b8_q6]
  decide

/-- Kernel-verified validity of `tammes18BV8Cert` (no `native_decide`, no extra axioms). -/
theorem tammes18BV8Cert_valid : tammes18BV8Cert.isValid = true := by
  unfold BVCert8.isValid
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩ := t18b8_basic
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hb0, hb1, hb2, hb3, hb4, hb5, hb6,
    t18b8_cF0, t18b8_cF1, t18b8_cF2, t18b8_cF3, t18b8_cF4, t18b8_cF5, t18b8_cF6, t18b8_cF7, t18b8_cF8,
    t18b8_cS0, t18b8_cS1,
    t18b8_cM0, t18b8_cM1, t18b8_cM2, t18b8_cM3, t18b8_cM4, t18b8_cM5, t18b8_cM6,
    t18b8_eq2, t18b8_eq3]
  rfl

private theorem tammes18BV8Cert_bound_lt_18 : tammes18BV8Cert.bound < 18 := by
  have hnum : tammes18BV8Cert.boundNum < 18 * (tammes18BV8Cert.dK : ℤ) := by decide
  have hdK : (0 : ℝ) < (tammes18BV8Cert.dK : ℝ) := by norm_num [tammes18BV8Cert]
  rw [BVCert8.bound, div_lt_iff₀ hdK]
  have hnumR : (tammes18BV8Cert.boundNum : ℝ) < 18 * (tammes18BV8Cert.dK : ℝ) := by exact_mod_cast hnum
  linarith

/-- **Certified spherical-code upper bound on `S²`**:
every `(n, 317 / 500)`-spherical code on `S²` has at most `17` points (`A(3, 317/500) ≤ 17`). -/
theorem sphericalCode_three_upper_317_500 {n : ℕ} {p : Fin n → UnitSphere}
    (hp : IsSphericalCode p (317 / 500 : ℝ)) : n ≤ 17 := by
  have hs : tammes18BV8Cert.s = (317 / 500 : ℝ) := by norm_num [BVCert8.s, tammes18BV8Cert]
  have hle : (n : ℝ) ≤ tammes18BV8Cert.bound := tammes18BV8Cert.sound tammes18BV8Cert_valid (hs ▸ hp)
  have hlt : (n : ℝ) < 18 := lt_of_le_of_lt hle tammes18BV8Cert_bound_lt_18
  have hnat : n < 18 := by exact_mod_cast hlt
  omega

/-- **Certified Tammes `N = 18` strict upper bound**:
every `18`-point configuration on `S²` with minimum separation `θ` satisfies
`θ < arccos (317 / 500) ≈ 50.65414°`. -/
theorem tammes_18_strict_upper_317_500 {p : Fin 18 → UnitSphere} {θ : ℝ}
    (hp : IsSeparated p θ) : θ < Real.arccos (317 / 500 : ℝ) := by
  by_contra h
  push Not at h
  have hsep : IsSeparated p (Real.arccos (317 / 500 : ℝ)) := fun i j hij => le_trans h (hp i j hij)
  have hcode : IsSphericalCode p (317 / 500 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Real.arccos (317 / 500 : ℝ) := Real.arccos_nonneg _
    have hpi : Real.arccos (317 / 500 : ℝ) ≤ Real.pi := Real.arccos_le_pi _
    have hc : Real.cos (Real.arccos (317 / 500 : ℝ)) = (317 / 500 : ℝ) :=
      Real.cos_arccos (by norm_num) (by norm_num)
    rw [← hc]
    exact (isSeparated_iff_isSphericalCode p h0 hpi).mp hsep
  have hle := sphericalCode_three_upper_317_500 hcode
  omega

end LeanTammesProblem.Tammes18
