module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Points on the unit sphere of `ℝ³`

The few definitions the Tammes `N = 18` upper bound uses: the unit sphere as a subtype of
Mathlib's `EuclideanSpace ℝ (Fin 3)`, its angular distance, spherical codes and separated
configurations. Ported from LeanGeodesy (`LeanGeodesy/Spherical/Packing.lean`).
-/

@[expose] public section

namespace LeanTammesProblem.Tammes18

open Real InnerProductGeometry

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `S²`. -/
abbrev UnitSphere := {x : E3 // ‖x‖ = 1}

theorem inner_self_of_norm_one {v : E3} (hv : ‖v‖ = 1) : (inner ℝ v v : ℝ) = 1 := by
  rw [real_inner_self_eq_norm_sq, hv, one_pow]

/-- The angular (geodesic) distance between two points of the unit sphere. -/
noncomputable def geoDist (x y : UnitSphere) : ℝ :=
  angle x.1 y.1

theorem geoDist_eq_arccos_inner (x y : UnitSphere) :
    geoDist x y = arccos (inner ℝ x.1 y.1) :=
  by simp [geoDist, angle, x.2, y.2]

theorem cos_geoDist (x y : UnitSphere) :
    cos (geoDist x y) = inner ℝ x.1 y.1 := by
  rw [geoDist, cos_angle, x.2, y.2, mul_one, div_one]

theorem geoDist_nonneg (x y : UnitSphere) : 0 ≤ geoDist x y :=
  angle_nonneg x.1 y.1

theorem geoDist_le_pi (x y : UnitSphere) : geoDist x y ≤ π :=
  angle_le_pi x.1 y.1

theorem geoDist_ge_iff_inner_le {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) (x y : UnitSphere) :
    θ ≤ geoDist x y ↔ inner ℝ x.1 y.1 ≤ cos θ := by
  constructor
  · intro h
    rw [← cos_geoDist]
    exact antitoneOn_cos ⟨h0, hπ⟩ ⟨geoDist_nonneg x y, geoDist_le_pi x y⟩ h
  · intro h
    rw [geoDist_eq_arccos_inner, ← arccos_cos h0 hπ]
    exact arccos_le_arccos h

theorem inner_le_one (x y : UnitSphere) : inner ℝ x.1 y.1 ≤ 1 := by
  have h := abs_real_inner_le_norm x.1 y.1
  rw [x.2, y.2, mul_one] at h
  exact (abs_le.mp h).2

theorem neg_one_le_inner (x y : UnitSphere) : -1 ≤ inner ℝ x.1 y.1 := by
  have h := abs_real_inner_le_norm x.1 y.1
  rw [x.2, y.2, mul_one] at h
  exact (abs_le.mp h).1

/-- `p` is a spherical code with all pairwise inner products at most `t`. -/
def IsSphericalCode {n : ℕ} (p : Fin n → UnitSphere) (t : ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → inner ℝ (p i).1 (p j).1 ≤ t

/-- A `θ`-separated configuration. -/
def IsSeparated {n : ℕ} (p : Fin n → UnitSphere) (θ : ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → θ ≤ geoDist (p i) (p j)

theorem isSeparated_iff_isSphericalCode {n : ℕ} (p : Fin n → UnitSphere) {θ : ℝ}
    (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    IsSeparated p θ ↔ IsSphericalCode p (cos θ) := by
  simp only [IsSeparated, IsSphericalCode, geoDist_ge_iff_inner_le h0 hπ]

end LeanTammesProblem.Tammes18
