module

public import UniformCount.InteriorSite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A scalar support inequality for the four rows in the saturation proof.
An output beyond an endpoint forces slack at both ends for each other row. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

namespace Reflection

variable {B : Fin 4 → Fin 4 → ℝ} {s M : ℝ} {r f x : Fin 4 → ℝ}

structure Rows (B : Fin 4 → Fin 4 → ℝ) (s : ℝ) : Prop where
  pos : 0 < s
  sum : ∀ i, ∑ j, B i j = 1
  diag : ∀ i, B i i = -s
  off : ∀ i j, i ≠ j → s ≤ B i j

def Balanced (f : Fin 4 → ℝ) := ∀ i, |f i| ≤ ∑ j ∈ univ.erase i, |f j|

def row (B : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (i : Fin 4) := ∑ j, B i j*x j

theorem Rows.sum_pair (h : Rows B s) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ M)
    {i j} (hne : i ≠ j) : 0 ≤ row B x i+row B x j ∧ row B x i+row B x j ≤ 2*M := by
  have pos (k) : 0 ≤ B i k + B j k := by
    by_cases e : i = k
    · subst k; rw [h.diag]; linarith [h.off j i hne.symm]
    by_cases d : j = k
    · subst k; rw [h.diag]; linarith [h.off i j hne]
    linarith [h.off i k e,h.off j k d,h.pos]
  unfold row; rw [← sum_add_distrib]
  simp_rw [← add_mul]
  refine ⟨sum_nonneg (fun k _ => mul_nonneg (pos k) (hx k).1),?_⟩
  exact (sum_le_sum (s := univ) (fun k _ =>
    mul_le_mul_of_nonneg_left (hx k).2 (pos k))).trans (by rw [← sum_mul,sum_add_distrib,h.sum,h.sum]; linarith)

theorem Rows.diff (h : Rows B s) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ M)
    {i j} (hne : i ≠ j) : row B x i-row B x j ≤ M := by
  let m (k) := s-(if k = i then 2*s else 0)-(if k = j then 2*s else 0)
  have tot : ∑ k, m k = 0 := by simp [m,sum_sub_distrib]; ring
  have le (k) : m k ≤ B i k ∧ m k ≤ B j k := by
    by_cases e : k = i
    · subst k; simp [m,hne,h.diag]; constructor <;> linarith [h.off j i hne.symm,h.pos]
    by_cases d : k = j
    · subst k; simp [m,hne.symm,h.diag]; constructor <;> linarith [h.off i j hne,h.pos]
    simp [m,e,d,h.off _ _ (Ne.symm e),h.off _ _ (Ne.symm d)]
  have hh := sum_le_sum (s := univ) fun k _ =>
    mul_le_mul_of_nonneg_left (hx k).2 (sub_nonneg.mpr (le k).1)
  have hh' := sum_nonneg (s := univ) fun k _ => mul_nonneg (sub_nonneg.mpr (le k).2) (hx k).1
  rw [← sum_mul,sum_sub_distrib,h.sum,tot] at hh
  simp only [sub_mul,sum_sub_distrib] at hh hh'
  unfold row; linarith

theorem slack {u v a : ℝ} (h : a ≤ u) (h' : a ≤ M-u) :
    a*|v| ≤ M*max v 0-u*v := by
  rcases le_total v 0 with e|e
  · rw [abs_of_nonpos e,max_eq_right e]
    linarith [mul_le_mul_of_nonpos_right h e]
  rw [abs_of_nonneg e,max_eq_left e]
  linarith [mul_le_mul_of_nonneg_right h' e]

theorem compensate (hf : Balanced f) (i : Fin 4)
    (e : ℝ) (he : 0 ≤ e) (h1 : -e ≤ r i) (h2 : -e ≤ M-r i)
    (h3 : ∀ j, i ≠ j → e ≤ r j ∧ e ≤ M-r j) :
    ∑ j, r j*f j ≤ ∑ j, M*max (f j) 0 := by
  rw [← sub_nonneg,← sum_sub_distrib,← add_sum_erase _ _ (mem_univ i)]
  have hh := sum_le_sum (s := univ.erase i) (fun j hj =>
    slack (v := f j) (h3 j (mem_erase.mp hj).1.symm).1 (h3 j (mem_erase.mp hj).1.symm).2)
  rw [← mul_sum] at hh
  linarith [slack (v := f i) h1 h2,mul_le_mul_of_nonneg_left (hf i) he]

theorem Rows.support (h : Rows B s) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ M)
    (hf : Balanced f) : ∑ j, row B x j*f j ≤ ∑ j, M*max (f j) 0 := by
  have hm := (hx 0).1.trans (hx 0).2
  by_cases e : ∃ i, row B x i < 0
  · obtain ⟨i,hi⟩ := e
    apply compensate hf i (-row B x i) (by linarith) (by linarith) (by linarith)
    intro j hj
    constructor <;> linarith [(h.sum_pair hx hj).1,h.diff hx hj.symm]
  by_cases d : ∃ i, M < row B x i
  · obtain ⟨i,hi⟩ := d
    apply compensate hf i (row B x i-M) (by linarith) (by linarith) (by linarith)
    intro j hj
    constructor <;> linarith [(h.sum_pair hx hj).2,h.diff hx hj]
  push Not at e d
  exact sum_le_sum fun j _ => by linarith [slack (v := f j) (e j) (sub_nonneg.mpr (d j))]

end Reflection

end UniformCount.Columns
