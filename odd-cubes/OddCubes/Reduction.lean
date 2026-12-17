module

public import OddCubes.ProfileConstruction
public import OddCubes.UniformRemovalProof
public import OddCubes.Transitive
public import OddCubes.Upper

/-! # Lower and upper bounds along odd degrees

Only the lower bound uses the primitive classification. -/

@[expose] public section
open Filter Equiv
namespace OddCubes

/-- Separate the counting argument from the three structural lemmas. -/
theorem liminf_of_inputs (hr : UniformRemoval) (hp : ProfileConstruction)
    (hc : TransitiveTypes) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Odd n →
      (1 / 6 - ε) * (n : ℝ) ≤ gamma (Perm (Fin n))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, Odd n ∧
      (gamma (Perm (Fin n)) : ℝ) ≤ (1 / 6 + ε) * n) :=
  ⟨odd_symmetric_lower (density_of_profiles hr hp)
    (exceptional_small_of_sdiff_bound hc.count), upper_along_odd_degrees⟩

end OddCubes
