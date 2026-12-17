module

public import CoprimeThirds.DescentBase

/-! # Trimmed solutions and high-density lifts -/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank.Nine
open Finset
open scoped Pointwise

variable {n m : ℕ} [NeZero m]

def high (A : Finset (ZMod n)) (hd : 3*m ∣ n) :=
  univ.filter fun x => (9:ℝ)/10 ≤ density A hd x

def Trimmed (A : Finset (ZMod n)) (hm : m ∣ n) (ε : ℝ) : Prop :=
  ∀ i j : ZMod m, Nat.Coprime (i.val.gcd j.val) m →
    ∃ X ⊆ fiber A hm i, ∃ Y ⊆ fiber A hm j, ∃ Z ⊆ fiber A hm (i+j),
      Disjoint (X+Y) Z ∧
      (#(fiber A hm i) : ℝ) ≤ #X + ε * (↑(n/m : ℕ) : ℝ) ∧
      (#(fiber A hm j) : ℝ) ≤ #Y + ε * (↑(n/m : ℕ) : ℝ) ∧
      (#(fiber A hm (i+j)) : ℝ) ≤ #Z + ε * (↑(n/m : ℕ) : ℝ)

end CoprimeThirds.Rank.Nine
