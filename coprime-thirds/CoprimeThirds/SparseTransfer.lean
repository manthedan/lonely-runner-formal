module

public import CoprimeThirds.SparsePrimes

/-! A finite containment estimate with a uniform linear gap transfers
to a density and symmetric difference estimate for sparse sets. -/

@[expose] public section
namespace CoprimeThirds
open Finset

def relevant (n K : ℕ) := 9 ∣ n ∨ 15 ∣ n ∨ (n/3).minFac ≤ K

def Stable {n : ℕ} [NeZero n] (K : ℕ) (ε δ : ℝ) (A : Finset (ZMod n)) : Prop :=
  (#A : ℝ) ≤ bound n + ε * n ∧
    (relevant n K → (bound n : ℝ) ≤ #A + δ * n →
      ∃ T : Finset (ZMod n), Listed T ∧
        (#(A \ T) : ℝ) + #(T \ A) ≤ ε * n)

end CoprimeThirds
