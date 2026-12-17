module

public import RankThree.Cocycle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! A cyclic model for one-dimensional lifting. The two blocks B and C
cover the line. Their representatives need not be compatible. We compare
them by completing subsets to zero in the other block. -/
@[expose] public section
namespace RankThree
open Finset

variable {ι : Type} {p e : ℕ} {M : ℤ} {a : ι → ZMod p} {c : ι → ZMod e}
  {S B C : Finset ι} {j : ι} {F : ZMod p → ZMod e}

structure LineModel (S B C : Finset ι) (j : ι) (a : ι → ZMod p)
    (c : ι → ZMod e) (M : ℤ) (F : ZMod p → ZMod e) : Prop where
  zero : F 0 = 0
  step : ∀ t, ∃ z : ℤ, |z| ≤ 2*M ∧ (z : ZMod e) = F t + c j - F (t + a j)
  other : ∀ U ⊆ S, Disjoint U B →
    ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = (∑ i ∈ U, c i) + F (-(∑ i ∈ U, a i))
  approx : ∀ U ⊆ S, Disjoint U C →
    ∃ z : ℤ, |z| ≤ 2*M ∧ (z : ZMod e) = (∑ i ∈ U, c i) - F (∑ i ∈ U, a i)

theorem line_model [DecidableEq ι] (hB : B ⊆ S) (hC : C ⊆ S) (hBC : Disjoint B C)
    (hj : j ∈ S) (hjB : j ∉ B) (hjC : j ∉ C)
    (coverB : ∀ t, ∃ U ⊆ B, ∑ i ∈ U, a i = t)
    (coverC : ∀ t, ∃ U ⊆ C, ∑ i ∈ U, a i = t)
    (small : ∀ I ⊆ S, ∑ i ∈ I, a i = 0 → ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = ∑ i ∈ I, c i) :
    ∃ F, LineModel S B C j a c M F := by
  classical
  have aux (t : ZMod p) : ∃ U ⊆ B, (∑ i ∈ U, a i) = t ∧ (t = 0 → U = ∅) := by
    by_cases h : t = 0
    · exact ⟨∅, empty_subset _, by simp [h]⟩
    obtain ⟨U, hu, he⟩ := coverB t
    exact ⟨U, hu, he, fun e => (h e).elim⟩
  choose b hb hsum h0 using aux
  let F := fun t => ∑ i ∈ b t, c i
  have appr (U : Finset ι) (hu : U ⊆ S) (hd : Disjoint U C) :
      ∃ z : ℤ, |z| ≤ 2*M ∧ (z : ZMod e) = (∑ i ∈ U, c i) - F (∑ i ∈ U, a i) := by
    let t := ∑ i ∈ U, a i
    obtain ⟨V, hv, he⟩ := coverC (-t)
    have hd' := hd.mono_right hv
    have hd'' := hBC.mono (hb t) hv
    obtain ⟨z, hz, ez⟩ := small (U ∪ V) (union_subset hu (hv.trans hC))
      (by rw [sum_union hd', he]; exact add_neg_cancel _)
    obtain ⟨w, hw, ew⟩ := small (b t ∪ V) (union_subset ((hb t).trans hB) (hv.trans hC))
      (by rw [sum_union hd'', he, hsum, add_neg_cancel])
    refine ⟨z-w, (abs_sub _ _).trans (by omega), ?_⟩
    rw [Int.cast_sub, ez, ew, sum_union hd', sum_union hd'', add_sub_add_right_eq_sub]
  refine ⟨F, by simp [F, h0 0 rfl], ?_, ?_, appr⟩
  · intro t
    have hn : j ∉ b t := fun h => hjB (hb t h)
    have hd : Disjoint (insert j (b t)) C :=
      disjoint_insert_left.mpr ⟨hjC, hBC.mono_left (hb t)⟩
    obtain ⟨z, hz, he⟩ := appr _ (insert_subset hj ((hb t).trans hB)) hd
    rw [sum_insert hn, sum_insert hn, hsum, add_comm (a j), add_comm (c j)] at he
    exact ⟨z, hz, he⟩
  · intro U hu hd
    let t := -(∑ i ∈ U, a i)
    have hd' := hd.mono_right (hb t)
    obtain ⟨z, hz, he⟩ := small (U ∪ b t) (union_subset hu ((hb t).trans hB))
      (by rw [sum_union hd', hsum]; exact add_neg_cancel _)
    rw [sum_union hd'] at he
    exact ⟨z, hz, he⟩

end RankThree
