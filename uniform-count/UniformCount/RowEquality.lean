module

public import UniformCount.FourRows
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Equality in the four-row estimate with slack upper endpoints.
At every positive count the corresponding transposed sum vanishes. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

namespace Reflection

variable {B : Fin 4 → Fin 4 → ℝ} {s M : ℝ} {r f x : Fin 4 → ℝ}

theorem Rows.loss (h : Rows B s) (hx : ∀ i, 0 ≤ x i ∧ x i < M)
    (hf : Balanced f) (hl : ∑ j, M*max (f j) 0 ≤ ∑ j, row B x j*f j) :
    (∀ i, f i ≤ 0) ∧ ∑ j, row B x j*f j = 0 := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ x univ_nonempty
  have le := (h.support (fun j => ⟨(hx j).1,hi j (mem_univ _)⟩) hf)
  have non j : f j ≤ 0 := by
    by_contra! he
    have lt := sum_lt_sum (s := univ)
      (fun l _ => mul_le_mul_of_nonneg_right (hx i).2.le (le_max_right (f l) 0))
      ⟨j,mem_univ _,mul_lt_mul_of_pos_right (hx i).2 (he.trans_le (le_max_left ..))⟩
    exact (hl.trans le).not_gt lt
  have hu := h.support (fun j => ⟨(hx j).1,(hx j).2.le⟩) hf
  simp_rw [max_eq_right (non _),mul_zero,sum_const_zero] at hl hu
  exact ⟨non,hu.antisymm hl⟩

theorem Rows.vanish (h : Rows B s) (hx : ∀ i, 0 ≤ x i ∧ x i < M)
    (hf : Balanced f) (hl : ∑ j, M*max (f j) 0 ≤ ∑ j, row B x j*f j) :
    (∀ i, f i ≤ 0) ∧ ∀ i j k, i ≠ j → k ≠ i → k ≠ j → 0 < x i → 0 < x j → f k = 0 := by
  obtain ⟨non,hz⟩ := h.loss hx hf hl
  let g (i) := ∑ j, B j i*f j
  have le i : g i ≤ s*((∑ j, f j)-2*f i) := by
    have hh := sum_le_sum (s := univ.erase i) fun j hj =>
      mul_le_mul_of_nonpos_right (h.off _ _ (mem_erase.mp hj).1) (non j)
    rw [← mul_sum] at hh
    unfold g
    rw [← sum_erase_add _ (fun j => B j i*f j) (mem_univ i),h.diag,
      ← sum_erase_add _ f (mem_univ i)]
    linarith
  have neg i : g i ≤ 0 := by
    have he := hf i
    simp_rw [abs_of_nonpos (non _),sum_neg_distrib] at he
    exact (le i).trans (mul_nonpos_of_nonneg_of_nonpos h.pos.le
      (by linarith [sum_erase_add univ f (mem_univ i)]))
  have hs : ∑ i, g i*x i = 0 := by
    unfold g
    simp_rw [sum_mul]
    rw [sum_comm]
    simpa only [row,sum_mul,mul_right_comm _ (x _)] using hz
  have tight (i) (hi : 0 < x i) : 0 ≤ (∑ j, f j)-2*f i := by
    have hg := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonpos
      (fun i _ => mul_nonpos_of_nonpos_of_nonneg (neg i) (hx i).1)).mp hs i (mem_univ _))).resolve_right hi.ne'
    exact nonneg_of_mul_nonneg_right (by rw [← hg]; exact le i) h.pos
  refine ⟨non,fun i j k hij hki hkj hi hj => (non k).antisymm ?_⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun l => -f l)
    (subset_univ ({i,j,k} : Finset (Fin 4))) (fun l _ _ => neg_nonneg.mpr (non _))
  rw [sum_insert (by simp [hij,hki.symm]),Finset.sum_pair hkj.symm,sum_neg_distrib] at hh
  linarith [tight i hi,tight j hj]

end Reflection

end UniformCount.Columns
