module

public import RankThree.SignedAnchor
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Move from modulus e to pe and multiply by a factor of order e/M.
This ensures that the group exponent divides the new modulus and turns
a uniform fraction of the new modulus into a uniform multiple of M
when we divide back. -/
public section
namespace RankThree
open Finset

variable {p e D M : ℕ}

/-- Both the upper and lower bound on the scale matter. -/
theorem lift_scale (hp : 0 < p) (hD : 1 ≤ D) (hm : 1 ≤ M) (he : (100*D)*M ≤ e) :
    ∃ B : ℕ, 1 ≤ B ∧ 100*D*(B*M) ≤ p*e ∧ p*e ≤ B*(200*D*M) ∧
      ∃ φ : ZMod e →+ ZMod (p*e), ∀ z : ℤ, φ z = ((B:ℤ)*z : ℤ) := by
  let a := 100*D*M
  have ha : 0 < a := by unfold a; positivity
  let b := e / a
  have hb : 1 ≤ b := (Nat.le_div_iff_mul_le ha).mpr (by simpa using he)
  have h₁ : b*a ≤ e := Nat.div_mul_le_self _ _
  have h₂ : e ≤ 2*b*a := by
    have ht : e < (b+1)*a := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ ha
    exact ht.le.trans (Nat.mul_le_mul_right _ (by omega))
  let B := p*b
  refine ⟨B, Nat.mul_pos hp hb, ?_, ?_, ?_⟩
  · calc
      _ = p * (b*a) := by unfold B a; ring
      _ ≤ p*e := Nat.mul_le_mul_left _ h₁
  · calc
      p*e ≤ p * (2*b*a) := Nat.mul_le_mul_left _ h₂
      _ = _ := by unfold B a; ring
  · let φ : ZMod e →+ ZMod (p*e) := ZMod.lift e ⟨AddMonoidHom.mk'
      (fun z : ℤ => (B : ZMod (p*e)) * (z : ZMod (p*e))) (by intros; simp [mul_add]), by
        change (B : ZMod (p*e)) * ((e : ℤ) : ZMod (p*e)) = 0
        rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        exact ⟨b, by unfold B; ring⟩⟩
    refine ⟨φ, fun z => ?_⟩
    rw [Int.cast_mul, Int.cast_natCast]
    unfold φ
    rw [ZMod.lift_coe]
    rfl

variable {ι G : Type} [AddCommGroup G] {S : Finset ι}
  {y : ι → G} {c : ι → ZMod e}

theorem ShortRelations.rescale {B : ℕ} (h : ShortRelations p S y c M)
    (φ : ZMod e →+ ZMod (p*e)) (hφ : ∀ z : ℤ, φ z = ((B:ℤ)*z : ℤ)) :
    ShortRelations p S y (fun i => φ (c i)) (B*M : ℕ) := by
  intro I hi J hj hd hc hy
  obtain ⟨z,hz,ez⟩ := h I hi J hj hd hc hy
  refine ⟨B*z, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg _)
  · rw [← hφ, ez, map_sub, map_sum, map_sum]

end RankThree
