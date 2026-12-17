module

public import EvenCubes.LocalBound

@[expose] public section
namespace EvenCubes
open Finset

/-- The interval length fraction is chosen before the allowable
absolute error. This permits summing the estimate over a partition. -/
def ConditionalDensity : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ h : ℝ, 0 < h ∧ ∀ ξ : ℝ, 0 < ξ →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ A : Finset ℕ, Symmetric n A →
      (2/3+ε) * (n : ℝ) ≤ #A → (#(cubes n A) : ℝ) ≤ δ * (n : ℝ)^3 →
        ∀ g : ℕ, g ≤ K → Odd g → ¬3 ∣ g → LocalBound n A g h ξ

end EvenCubes
