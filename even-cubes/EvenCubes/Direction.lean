module

public import EvenCubes.Screen

/-! # The common orientation for a short interval -/

@[expose] public section
namespace EvenCubes.Screen
open Finset Counts

/-- All occupied totals outside the exceptional set admit a window
with the same upper endpoint. -/
def Ready (n L t : ℕ) (A : Finset ℕ) (κ : ℝ) (m : ℕ) : Prop :=
  m ∈ A ∧ ∃ Z : Finset ℕ, Window t m A Z κ ∧ Clean n m L Z

def Directed (n L : ℕ) (A B : Finset ℕ) (κ h : ℝ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ n → (b:ℝ) - a ≤ h*n →
    ∃ t : ℕ, κ*n ≤ t ∧ t ≤ n ∧
      ((∀ y ∈ A \ B, y ∈ Ico a b → κ*n ≤ y ∧ Ready n L t A κ y) ∨
       (∀ y ∈ A \ B, y ∈ Ico a b → κ*n ≤ ((n-y : ℕ) : ℝ) ∧ Ready n L t A κ (n-y)))

def Directions : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∃ h : ℝ, 0 < h ∧ ∃ L₀ : ℕ,
    ∀ L ≥ L₀, 1 ≤ κ*L ∧ ∀ ξ : ℝ, 0 < ξ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ A : Finset ℕ, Symmetric n A → (2/3+ε) * (n : ℝ) ≤ #A →
        (#(cubes n A) : ℝ) ≤ δ * (n : ℝ)^3 →
          ∃ B : Finset ℕ, (#B : ℝ) ≤ ξ*n ∧ Directed n L A B κ h

end EvenCubes.Screen
