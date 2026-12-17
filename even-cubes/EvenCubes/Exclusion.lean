module

public import EvenCubes.Reciprocal
public import EvenCubes.Definitions

/-! # Local exclusion of odd totals, the interface between §§3 and 6 -/

@[expose] public section
namespace EvenCubes
open Finset

/-- The direction may vary between intervals but is shared by every
residue class within each interval. -/
def Excludes (n L : ℕ) (A B : Finset ℕ) (h : ℝ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ n → (b : ℝ) - a ≤ h*n →
    (∀ y ∈ A \ B, y ∈ Ico a b → y % 2 = 1 → ¬3 ∣ y → ¬Reciprocal.good L y) ∨
    (∀ y ∈ A \ B, y ∈ Ico a b → y % 2 = 1 → ¬3 ∣ n-y → ¬Reciprocal.good L (n-y))

/-- The uniform conclusion of the short-interval and profile estimates. -/
def Exclusion : Prop :=
  ∀ ε ξ : ℝ, 0 < ε → 0 < ξ → ∀ L₀ : ℕ, ∃ L : ℕ, L₀ ≤ L ∧
    ∃ h : ℝ, 0 < h ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, Even n →
      ∀ A : Finset ℕ, Symmetric n A → (2/3+ε) * (n : ℝ) ≤ #A →
        (#(cubes n A) : ℝ) ≤ δ * (n : ℝ)^3 →
          ∃ B : Finset ℕ, (#B : ℝ) ≤ ξ*n ∧ Excludes n L A B h

end EvenCubes
