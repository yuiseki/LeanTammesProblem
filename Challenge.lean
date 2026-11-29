module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

public section

/-!
# Advertised statement: `T(18) ≤ 50.6542°`

The Tammes problem asks for the largest angle `T(n)` such that `n` points can be placed on the
unit sphere of `ℝ³` with every pair at angular distance at least `T(n)`.

`LeanTammesProblem.tammes18_upper` says that `T(18) ≤ 50.6542°`: if 18 unit vectors of
`EuclideanSpace ℝ (Fin 3)` are pairwise at angle (`InnerProductGeometry.angle`, in radians) at
least `b * π / 180`, then `b ≤ 50.6542`. The bound `50.6542` is written as
`([(253271, 1)].map fun t => t.1 * √t.2).sum / 5000`, the shape of Leaps in Bounds'
`RadicalUpperBound 18 [(253271, 1)] 5000` (`formal/LeapsInBounds/Statements/Tammes.lean` and
`Radical.lean` in `github.com/daniel-munro/leaps-in-bounds`) with its definitions unfolded, so the
statement uses Mathlib's definitions only and matches theirs by `Iff.rfl`.

The previously best published upper bound is Robinson's (1961), `T(18) ≤ 50.68095°`.
-/

/-- **`T(18) ≤ 50.6542°`.** Any 18 unit vectors in `ℝ³` that are pairwise at angle at least
`b°` satisfy `b ≤ 253271 / 5000 = 50.6542`. -/
theorem LeanTammesProblem.tammes18_upper :
    ∀ b : ℝ, ∀ x : Fin 18 → EuclideanSpace ℝ (Fin 3),
      ((∀ i, ‖x i‖ = 1) ∧
        ∀ i j, i ≠ j → b * Real.pi / 180 ≤ InnerProductGeometry.angle (x i) (x j)) →
      b ≤ (([(253271, 1)] : List (ℤ × ℕ)).map fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
        ((5000 : ℕ) : ℝ) := by
  sorry
