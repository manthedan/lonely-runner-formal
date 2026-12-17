module

public import Gain55.Core

@[expose] public section

/-!
A projection argument for §4. The full-grid sum of the correlations of
a real simple function is nonnegative. For an indicator F supported on
an invariant set A this bounds the total one-sided disagreement by
(grid size) times |A| / 4. The same bound holds after dropping nonunits.
-/

open MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {p h : ℕ}

def grid (p h : ℕ) (F : SF) : SF :=
  ∑ j ∈ Finset.range (p^h), shift (offset p h j) F

theorem offset_add (p h j : ℕ) :
    offset p h 1 + offset p h j = offset p h (j+1) := by
  simp only [offset, Nat.cast_add, Nat.cast_one, ← AddCircle.coe_add]
  congr 1
  ring

theorem grid_inv (hp : p.Prime) (F : SF) (j : ℕ) (t) :
    grid p h F (t + offset p h j) = grid p h F t := by
  have h0 : offset p h 0 = 0 := by simp [offset]
  have hq : offset p h (p^h) = 0 := by
    have hh : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    rw [offset,Nat.cast_pow,div_self (by positivity), AddCircle.coe_eq_zero_iff]
    exact ⟨1, by simp⟩
  have hs (s) : grid p h F (s + offset p h 1) = grid p h F s := by
    simp only [grid, sf_sum_apply, shift_apply, add_assoc, offset_add]
    have he := (Finset.sum_range_succ' (fun x => F (s + offset p h x)) (p^h)).symm.trans
      (Finset.sum_range_succ (fun x => F (s + offset p h x)) (p^h))
    rw [h0,hq] at he
    exact add_right_cancel he
  induction j generalizing t with
  | zero => rw [h0, add_zero]
  | succ j ih => rw [← offset_add, ← add_assoc, ih, hs]

theorem grid_psd (hp : p.Prime) (h : ℕ) (F : SF) :
    0 ≤ ∑ j ∈ Finset.range (p^h), av (F * shift (offset p h j) F) := by
  have he : av (grid p h F * grid p h F) =
      ((p^h:ℕ):ℝ) * av (grid p h F * F) := by
    conv => lhs; rhs; rhs; unfold grid
    rw [Finset.mul_sum,map_sum]
    simp_rw [fun j => av_mul_shift F (grid_inv hp (h:=h) F j)]
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have h0 := av_nn (F:=grid p h F * grid p h F)
    (fun t => mul_self_nonneg (grid p h F t))
  rw [he, mul_comm (grid p h F) F, grid, Finset.mul_sum, map_sum] at h0
  have hp0 := hp.pos
  exact nonneg_of_mul_nonneg_right h0 (by positivity)

theorem grid_quarter (hp : p.Prime) (h : ℕ) {A F : SF}
    (hi : ∀ j t, A (t + offset p h j) = A t)
    (hb : ∀ t, A t = 0 ∨ A t = 1) (hf : ∀ t, 0 ≤ F t ∧ F t ≤ A t) :
    (∑ j ∈ unitSet p h, (av F - av (F * shift (offset p h j) F))) ≤
      ((p^h:ℕ):ℝ) * av A / 4 := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun j => ¬ p ∣ j) (Finset.range (p^h))) ?_) ?_
  · intro j _ _
    apply sub_nonneg.mpr
    apply av_mono
    intro t
    rw [mul_apply, shift_apply]
    exact mul_le_of_le_one_right (hf t).1 ((hf _).2.trans (by rcases hb (t+offset p h j) with
      h|h <;> simp [h]))
  have hA : A * A = A := by
    apply SimpleFunc.ext
    intro t
    rcases hb t with h|h <;> simp [h]
  have hF : A * F = F := by
    apply SimpleFunc.ext
    intro t
    rw [mul_apply]
    rcases hb t with h|h
    · rw [h,zero_mul]; linarith [(hf t).1,(hf t).2]
    · rw [h,one_mul]
  have he (j) : av ((F+F-A) * shift (offset p h j) (F+F-A)) =
      av A - 4 * (av F - av (F * shift (offset p h j) F)) := by
    have hs : shift (offset p h j) A = A := SimpleFunc.ext (hi j)
    simp only [map_sub,map_add,hs,sub_mul,add_mul,mul_sub,mul_add,hA,
      mul_comm F A,hF,av_mul_shift F (hi j)]
    ring
  have ht := grid_psd hp h (F+F-A)
  simp_rw [he] at ht
  rw [Finset.sum_sub_distrib,← Finset.mul_sum, Finset.sum_const,Finset.card_range,
      nsmul_eq_mul] at ht
  linarith

end LonelyRunner.Gain55
