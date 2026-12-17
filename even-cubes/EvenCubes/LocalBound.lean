module

public import EvenCubes.Total

@[expose] public section
namespace EvenCubes
open Finset

noncomputable def rate (g : ℕ) : ℝ := if 5 ∣ g then 56/100 else 65/100

/-- On a short interval use the same orientation for every residue. -/
def LocalBound (n : ℕ) (A : Finset ℕ) (g : ℕ) (h ξ : ℝ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ n → (b:ℝ) - a ≤ h*n →
    ∃ c : ZMod g, (c = 0 ∨ c = (n : ZMod g)) ∧
      ∀ i : ZMod g, IsUnit (i-c) →
        (#((Ico a b).filter fun x => x ∈ A ∧ x % 2 = 1 ∧ (x : ZMod g) = i) : ℝ) ≤
          rate g * ((b:ℝ) - a) / (2*g) + ξ*n

end EvenCubes
