module

public import OddCubes.Sharp
public import OddCubes.Reduction

open Filter Equiv

@[expose] public section

namespace OddCubes

/-- Uniform positive-density form of the additive theorem. -/
theorem odd_cube_density (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      ∀ A : Finset ℕ, Symmetric n A → (2 / 3 + ε) * (n : ℝ) ≤ A.card →
        δ * (n : ℝ)^3 ≤ (cubes n A).card :=
  density_of_profiles uniformRemoval profileConstruction ε hε

/-- Equality examples at every positive multiple of three. -/
theorem sharp (n : ℕ) (hn : 0 < n) (h3 : 3 ∣ n) :
    ∃ A : Finset ℕ, Symmetric n A ∧ 3 * A.card = 2 * n ∧ cubes n A = ∅ :=
  sharp_example n hn h3

/-- Arbitrarily large odd degrees have covering ratio at most 1/6 + ε. -/
theorem odd_symmetric_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ (gamma (Perm (Fin n)) : ℝ) ≤ (1 / 6 + ε) * n :=
  upper_along_odd_degrees ε hε

/-- Two-sided ε formulation of the lower limit along odd degrees. -/
theorem odd_symmetric_liminf (classification : PrimitiveFourCycleTypes) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Odd n →
      (1 / 6 - ε) * (n : ℝ) ≤ gamma (Perm (Fin n))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, Odd n ∧
      (gamma (Perm (Fin n)) : ℝ) ≤ (1 / 6 + ε) * n) :=
  liminf_of_inputs uniformRemoval profileConstruction (transitiveTypes classification)

end OddCubes
