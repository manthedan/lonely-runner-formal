module

public import CoprimeThirds.RankBase
public import CoprimeThirds.MultiplesAux

/-! # Residue-class profiles and admissibility -/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank
open Finset

variable {n m : ℕ}

def fiber (A : Finset (ZMod n)) (hd : m ∣ n) (r : ZMod m) :=
  A.filter fun x => ZMod.castHom hd (ZMod m) x = r

def density (A : Finset (ZMod n)) (hd : m ∣ n) (r : ZMod m) : ℝ :=
  (#(fiber A hd r) : ℝ) / (↑(n/m : ℕ) : ℝ)

def Valid (Q : ℝ) (A : Finset (ZMod n)) (hd : m ∣ n) : Prop :=
  ∀ i j : ZMod m, Nat.Coprime (i.val.gcd j.val) m →
    L Q (density A hd i) + L Q (density A hd j) + L Q (density A hd (i+j)) ≤ 1

variable [NeZero n] [NeZero m]

lemma divisor_pos (hd : m ∣ n) : 0 < (↑(n/m : ℕ) : ℝ) := by
  exact_mod_cast Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) (NeZero.pos m)

lemma density_unit (A : Finset (ZMod n)) (hd : m ∣ n) : UnitRow (density A hd) := by
  intro r
  have h := divisor_pos hd
  refine ⟨div_nonneg (by positivity) h.le, ?_⟩
  rw [density,div_le_iff₀ h,one_mul]
  apply Nat.cast_le.mpr
  rw [← card_cast_fiber hd r]
  exact card_le_card fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩

end CoprimeThirds.Rank
