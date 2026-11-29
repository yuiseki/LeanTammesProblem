module

public import LeanTammesProblem.Tammes18.Tammes18BV8
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# `T(18) ≤ 50.6542°`

The degree-8 Bachoc–Vallentin three-point semidefinite programming bound on `S²` with
`s = 317/500` (`tammes_18_strict_upper_317_500`): every 18 points on the unit sphere that are
pairwise at least `θ` apart satisfy `θ < arccos (317/500) ≈ 50.65414426°`. Then
`arccos (317/500) ≤ 50.6542°` (`arccos_317_500_le_deg_506542`), by writing `cos 50.6542°` as
`cos (π/4 + 2h)` with `h = 28271 π / 1800000` and bounding `sin h`, `cos h` by their Taylor
polynomials (`Real.sin_bound`, `Real.cos_bound`) and `π` by `Real.pi_gt_d20`, `Real.pi_lt_d20`.

Ported from LeanGeodesy (`LeanGeodesy/Spherical/Tammes18BV8.lean`,
`LeanGeodesy/Spherical/Tammes18LeapsInBounds.lean`).
-/

public section

namespace LeanTammesProblem.Tammes18

open Real

/-- `cos 50.6542° ≤ 317 / 500`. -/
theorem cos_deg_506542_le : cos (253271 / 5000 * π / 180) ≤ 317 / 500 := by
  have hpL : (3.14159265358979323846 : ℝ) < π := pi_gt_d20
  have hpU : π < (3.14159265358979323847 : ℝ) := pi_lt_d20
  set h : ℝ := 28271 / 1800000 * π with hh
  have hx : 253271 / 5000 * π / 180 = π / 4 + 2 * h := by rw [hh]; ring
  have hhL : (28271 / 1800000 : ℝ) * 3.14159265358979323846 ≤ h := by rw [hh]; nlinarith
  have hhU : h ≤ (28271 / 1800000 : ℝ) * 3.14159265358979323847 := by rw [hh]; nlinarith
  have hpos : 0 < h := lt_of_lt_of_le (by norm_num) hhL
  have habs : |h| ≤ 1 := by rw [abs_of_pos hpos]; linarith
  have hsb := (abs_le.mp (sin_bound habs)).1
  have hcb := (abs_le.mp (cos_bound habs)).1
  rw [abs_of_pos hpos] at hsb hcb
  set hL : ℝ := (28271 / 1800000 : ℝ) * 3.14159265358979323846 with hLd
  set hU : ℝ := (28271 / 1800000 : ℝ) * 3.14159265358979323847 with hUd
  clear_value h hL hU
  -- lower bounds for `sin h` and `cos h`
  have hs : hL - hU ^ 3 / 6 - hU ^ 5 / 100 ≤ sin h := by
    have h3 : h ^ 3 ≤ hU ^ 3 := pow_le_pow_left₀ hpos.le hhU 3
    have h5 : h ^ 5 ≤ hU ^ 5 := pow_le_pow_left₀ hpos.le hhU 5
    linarith
  have hc : 1 - hU ^ 2 / 2 - hU ^ 4 * (5 / 96) ≤ cos h := by
    have h2 : h ^ 2 ≤ hU ^ 2 := pow_le_pow_left₀ hpos.le hhU 2
    have h4 : h ^ 4 ≤ hU ^ 4 := pow_le_pow_left₀ hpos.le hhU 4
    linarith
  set sL : ℝ := hL - hU ^ 3 / 6 - hU ^ 5 / 100 with hsLd
  set cL : ℝ := 1 - hU ^ 2 / 2 - hU ^ 4 * (5 / 96) with hcLd
  clear_value sL cL
  have hsL : 0 ≤ sL := by rw [hsLd, hLd, hUd]; norm_num
  have hcL : 0 ≤ cL := by rw [hcLd, hUd]; norm_num
  -- `cos (π/4 + 2h) = (√2 / 2) (1 - 2 sin² h - 2 sin h cos h)`
  rw [hx, cos_add, cos_pi_div_four, sin_pi_div_four, cos_two_mul, sin_two_mul,
    cos_sq', show √2 / 2 * (2 * (1 - sin h ^ 2) - 1) - √2 / 2 * (2 * sin h * cos h) =
      √2 / 2 * (1 - 2 * sin h ^ 2 - 2 * sin h * cos h) by ring]
  have hA : 1 - 2 * sin h ^ 2 - 2 * sin h * cos h ≤ 1 - 2 * sL ^ 2 - 2 * sL * cL := by
    have e1 : sL ^ 2 ≤ sin h ^ 2 := pow_le_pow_left₀ hsL hs 2
    have e2 : sL * cL ≤ sin h * cos h := mul_le_mul hs hc hcL (hsL.trans hs)
    linarith
  have hsq : (1.41421356 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hR : 1 - 2 * sL ^ 2 - 2 * sL * cL ≤ 317 / 500 * 1.41421356 := by
    rw [hsLd, hcLd, hLd, hUd]; norm_num
  have hs2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc √2 / 2 * (1 - 2 * sin h ^ 2 - 2 * sin h * cos h)
      ≤ √2 / 2 * (317 / 500 * 1.41421356) := by gcongr; exact hA.trans hR
    _ ≤ √2 / 2 * (317 / 500 * √2) := by gcongr
    _ = 317 / 500 := by rw [show √2 / 2 * (317 / 500 * √2) = 317 / 1000 * (√2 * √2) by ring, h22]; norm_num

/-- `arccos (317 / 500) ≤ 50.6542°`. -/
theorem arccos_317_500_le_deg_506542 : arccos (317 / 500) ≤ 253271 / 5000 * π / 180 := by
  have h0 : (0 : ℝ) ≤ 253271 / 5000 * π / 180 := by positivity
  have h1 : 253271 / 5000 * π / 180 ≤ π := by nlinarith [pi_pos]
  calc arccos (317 / 500) ≤ arccos (cos (253271 / 5000 * π / 180)) :=
        arccos_le_arccos cos_deg_506542_le
    _ = 253271 / 5000 * π / 180 := arccos_cos h0 h1

/-- **`T(18) ≤ 50.6542°`, as Leaps in Bounds states it** (`RadicalUpperBound 18 [(253271, 1)] 5000`,
unfolded into Mathlib's definitions). -/
theorem upper :
    ∀ b : ℝ, ∀ x : Fin 18 → EuclideanSpace ℝ (Fin 3),
      ((∀ i, ‖x i‖ = 1) ∧
        ∀ i j, i ≠ j → b * π / 180 ≤ InnerProductGeometry.angle (x i) (x j)) →
      b ≤ (([(253271, 1)] : List (ℤ × ℕ)).map fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
        ((5000 : ℕ) : ℝ) := by
  rintro b x ⟨hn, hang⟩
  let p : Fin 18 → UnitSphere := fun i => ⟨x i, hn i⟩
  have hp : IsSeparated p (b * π / 180) := fun i j hij => hang i j hij
  have hlt := (tammes_18_strict_upper_317_500 hp).trans_le arccos_317_500_le_deg_506542
  have hb : b < 253271 / 5000 := by
    have h1 : b * π < 253271 / 5000 * π := by linarith
    exact lt_of_mul_lt_mul_right h1 pi_pos.le
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_one,
    Real.sqrt_one, mul_one, add_zero, Int.cast_ofNat]
  norm_num
  linarith

end LeanTammesProblem.Tammes18
