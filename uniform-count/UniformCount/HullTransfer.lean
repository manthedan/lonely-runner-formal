module

public import UniformCount.FaceCompression
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuous transfers with a fixed source list. The feasible region
is closed since a test of the transfer uses strict slack on its support. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J]
  {y : I → XYZ} {w : I → ℝ} {v : J → XYZ} {u : J → ℝ}

def Under (u t : J → ℝ) := ∀ j, 0 ≤ t j ∧ (t j ≠ 0 → t j < u j)

def Transfer (y : I → XYZ) (w : I → ℝ) (v : J → XYZ) (u : J → ℝ) :=
  ∀ t : J → ℝ, Under u t → 0 < ∑ j, t j →
    ∃ s : I → ℝ, (∀ i, 0 ≤ s i ∧ s i < w i) ∧ 0 < ∑ i, s i ∧ (∑ i, s i) ≤ ∑ j, t j ∧
      ∀ k, ∑ i, s i * y i k = ∑ j, t j * v j k

theorem transfer_closed (y : I → XYZ) (w : I → ℝ) (v : J → XYZ) :
    IsClosed {u | Transfer y w v u} := by
  unfold Transfer
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun t => ?_
  by_cases h : 0 < ∑ j, t j →
      ∃ s : I → ℝ, (∀ i, 0 ≤ s i ∧ s i < w i) ∧ 0 < ∑ i, s i ∧ (∑ i, s i) ≤ ∑ j, t j ∧
        ∀ k, ∑ i, s i * y i k = ∑ j, t j * v j k
  · apply isClosed_of_closure_subset; exact fun _ _ _ => h
  simp only [h,imp_false]
  change IsClosed {u | Under u t}ᶜ
  rw [isClosed_compl_iff]
  unfold Under
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  rcases lt_trichotomy (t i) 0 with h|h|h
  · simp [not_le.mpr h]
  · simp [h]
  simpa [h.le,h.ne'] using
    (isOpen_lt (continuous_const (y := t i)) (continuous_apply (A := fun _ : J => ℝ) i))

theorem Transfer.cap (h : Transfer y w v u) (hx : Expensive y w)
    (ha : ∀ j, Available y (v j)) (j : J) : u j ≤ 1 := by
  classical
  by_contra! hl
  let t (k : J) : ℝ := if k = j then 1 else 0
  have ht : Under u t := by intro k; by_cases e : k = j <;> simp [t,e,hl]
  obtain ⟨s,hs,hp,hc,he⟩ := h t ht (by simp [t])
  obtain ⟨d,r,hd,hr,hr'⟩ := ha j
  have hh := hx s hs hp r d hr (fun k => by rw [he,hd]; simp [t,ite_mul])
    (fun k => by rw [hd]; exact hr' k)
  exact hh.not_ge (by simpa [t] using hc)

theorem Transfer.move (h : Transfer y w v u) (d : J) (a : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hs : (∑ j, a j) ≤ 1) (hp : 0 < ∑ j, a j)
    (he : ∀ l, ∑ j, a j * v j l = (v d l:ℝ))
    [DecidableEq J] {b : ℝ} (hb : 0 < b) (hf : ∀ j, b*a j ≤ u j) (hstrict : ∀ j, a j ≠ 0 → b*a j < u j) :
    Transfer y w v (fun j => u j - b*a j + if j = d then b else 0) := by
  intro t ht hpos
  let r := min (t d) b
  have hr := le_min (ht d).1 hb.le
  have hr' : r ≤ b := min_le_right ..
  let s j := (t j - if j = d then r else 0) + r*a j
  have fit : Under u s := by
    intro j
    have h1 := mul_nonneg hr (ha j)
    have h2 := mul_le_mul_of_nonneg_right hr' (ha j)
    by_cases e : j = d
    · subst j
      simp only [s,ite_true]
      have hd : t d < u d - b*a d + b := by
        by_cases e : t d = 0
        · linarith [hf d]
        simpa using (ht d).2 e
      refine ⟨add_nonneg (sub_nonneg.mpr (min_le_left ..)) h1,fun hn => ?_⟩
      rcases le_or_gt b (t d) with hle|hle
      · rw [show r = b from min_eq_right hle]; linarith
      rw [show r = t d from min_eq_left hle.le] at hn ⊢
      have hn' : a d ≠ 0 := fun e => hn (by simp [e])
      linarith [mul_lt_mul_of_pos_right hle (lt_of_le_of_ne (ha d) (Ne.symm hn')),hf d]
    simp only [s,ite_eq_right e,sub_zero]
    refine ⟨add_nonneg (ht j).1 h1,fun hn => ?_⟩
    by_cases hj : t j = 0
    ·
      have hh : r*a j < u j := by
        exact h2.trans_lt (hstrict j fun e => hn (by simp [hj,e]))
      linarith
    have hh := (ht j).2 hj
    simp only [ite_eq_right e] at hh
    linarith
  have sum : (∑ j, s j) = (∑ j, t j)-r+r*(∑ j, a j) := by
    simp [s,sum_add_distrib,sum_sub_distrib,← mul_sum]
  have positive : 0 < ∑ j, s j := by
    rw [sum]
    by_cases e : r = 0
    · simpa [e] using hpos
    have le : r ≤ ∑ j, t j := (min_le_left _ _).trans
      (single_le_sum (fun i _ => (ht i).1) (mem_univ d))
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr le) (mul_pos (lt_of_le_of_ne hr (Ne.symm e)) hp)
  obtain ⟨p,hp,hp',hc,hv⟩ := h s fit positive
  refine ⟨p,hp,hp',hc.trans (by rw [sum]; nlinarith),fun l => ?_⟩
  rw [hv]
  simp only [s,add_mul,sub_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true,mul_assoc,← mul_sum,he]
  ring

end UniformCount.Columns
