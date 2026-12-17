module

public import Mathlib

/-! # Tail of the reciprocal sum above a fixed cutoff

All integers above the cutoff may be counted in the union bound.
The midpoint itself is positive, which avoids a boundary term for zero.
-/

@[expose] public section
namespace EvenCubes.Midpoint
open Finset

variable {n L p : ℕ}

noncomputable def tailLoss (n L y : ℕ) : ℝ :=
  ∑ p ∈ Ioc L n with p ∣ y, 1 / (p : ℝ)

private lemma squares (s : Finset ℕ) (hL : 0 < L) (hs : ∀ p ∈ s, L < p) :
    ∑ p ∈ s, 1 / ((p : ℝ) * p) ≤ 1 / L := by
  induction s using induction_on_min generalizing L with
  | empty => simp
  | insert p s hp ih =>
    have hLp := hs p (mem_insert_self p s)
    rw [sum_insert (fun h ↦ (hp p h).false)]
    refine le_trans (add_le_add le_rfl (ih (hL.trans hLp) hp)) ?_
    have h : (L : ℝ) + 1 ≤ p := by exact_mod_cast hLp
    have hp0 := hL.trans hLp
    field_simp
    nlinarith

private lemma multiples (n : ℕ) (hp : 0 < p) :
    (#((Icc 1 n).filter (p ∣ ·)) : ℝ) ≤ n / (p : ℝ) := by
  have h : #((Icc 1 n).filter (p ∣ ·)) ≤ #(Icc 1 (n/p)) := by
    apply card_le_card_of_injOn (· / p)
    · intro x hx
      obtain ⟨hx,hd⟩ := mem_filter.mp hx
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) hp, Nat.div_le_div_right h₂⟩
    · intro x hx y hy he
      exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
        ((congrArg (· * p) he).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right p h).trans (Nat.div_mul_le_self n p)

theorem tail_total (n : ℕ) (hL : 0 < L) :
    ∑ y ∈ Icc 1 n, tailLoss n L y ≤ (n : ℝ) / L := by
  unfold tailLoss
  simp_rw [sum_filter]
  rw [sum_comm, div_eq_mul_one_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (squares (Ioc L n) hL (fun _ hp => (mem_Ioc.mp hp).1)) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h := multiples n (hL.trans (mem_Ioc.mp hp).1)
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1 / (p : ℝ))).trans_eq (by ring)

theorem tail_exception (n : ℕ) (hL : 0 < L) {ξ : ℝ} (hξ : 0 < ξ) (hcut : 1 / ξ^2 ≤ L) :
    ∃ B : Finset ℕ, (#B : ℝ) ≤ ξ*n ∧ ∀ y ∈ Icc 1 n, y ∉ B → tailLoss n L y ≤ ξ := by
  let B := (Icc 1 n).filter fun y => ξ < tailLoss n L y
  refine ⟨B,?_,fun y hy h => le_of_not_gt fun he => h (mem_filter.mpr ⟨hy,he⟩)⟩
  have h : (#B : ℝ) * ξ ≤ (n : ℝ) / L := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (fun y (hy : y ∈ B) => (mem_filter.mp hy).2.le)).trans ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..) ?_) (tail_total n hL)
    intro y _ _
    exact sum_nonneg fun _ _ => by positivity
  have h₀ := (div_le_iff₀ (by positivity : 0 < ξ^2)).mp hcut
  apply le_of_mul_le_mul_right _ hξ
  refine h.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) n)]

end EvenCubes.Midpoint
