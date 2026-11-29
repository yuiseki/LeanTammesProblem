module

public import LeanTammesProblem

public section

/-!
# Proved solution

The proof is `LeanTammesProblem.Tammes18.upper`: the degree-8 Bachoc–Vallentin bound
`θ < arccos (317 / 500)` (`LeanTammesProblem.Tammes18.tammes_18_strict_upper_317_500`), checked in
the kernel by `decide`, followed by `arccos (317 / 500) ≤ 50.6542°`
(`LeanTammesProblem.Tammes18.arccos_317_500_le_deg_506542`).
-/

theorem LeanTammesProblem.tammes18_upper :
    ∀ b : ℝ, ∀ x : Fin 18 → EuclideanSpace ℝ (Fin 3),
      ((∀ i, ‖x i‖ = 1) ∧
        ∀ i j, i ≠ j → b * Real.pi / 180 ≤ InnerProductGeometry.angle (x i) (x j)) →
      b ≤ (([(253271, 1)] : List (ℤ × ℕ)).map fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
        ((5000 : ℕ) : ℝ) :=
  LeanTammesProblem.Tammes18.upper
