module

public import EvenCubes.Sharp
public import EvenCubes.Density
public import EvenCubes.Upper
public import EvenCubes.Transitive

open Filter Equiv

@[expose] public section

namespace EvenCubes

/-- Uniform positive-density form of the additive theorem. -/
theorem even_cube_density (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∀ A : Finset ℕ, Symmetric n A → (2 / 3 + ε) * (n : ℝ) ≤ A.card →
        δ * (n : ℝ)^3 ≤ (cubes n A).card :=
  density ε hε

/-- Equality examples at every positive multiple of three. -/
theorem sharp (n : ℕ) (hn : 0 < n) (h3 : 3 ∣ n) :
    ∃ A : Finset ℕ, Symmetric n A ∧ 3 * A.card = 2 * n ∧ cubes n A = ∅ :=
  sharp_example n hn h3

/-- Arbitrarily large even degrees have covering ratio at most 1/6 + ε. -/
theorem even_alternating_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, Even n ∧ (gamma (alternatingGroup (Fin n)) : ℝ) ≤ (1 / 6 + ε) * n :=
  upper_along_even_degrees ε hε

/-- Two-sided ε formulation of the lower limit along even degrees. -/
theorem even_alternating_liminf (classification : PrimitiveFourCycleTypes) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
      (1 / 6 - ε) * (n : ℝ) ≤ gamma (alternatingGroup (Fin n))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, Even n ∧
      (gamma (alternatingGroup (Fin n)) : ℝ) ≤ (1 / 6 + ε) * n) :=
  ⟨lower_of_density classification even_cube_density, even_alternating_upper⟩

end EvenCubes
