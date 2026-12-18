module

public import UniformCount.CenterPair
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith

/-! Two marks in any finite abelian group, and three aperiodic marks.
The directions with more than one unit of weight must carry nonzero
marks, a condition tested by counting levels in applications. -/

@[expose] public section
noncomputable section
namespace UniformCount.Center
open Finset
open Planar (Point)

variable {I G : Type} [Fintype I] [AddCommGroup G] [Finite G]
  {v : I → Point} {w : I → ℝ} {p q : Point} {a : Vec}
  {χ : Point →+ G} {A : Finset G}

theorem one_wide (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hc : Cap v w 2) (hm : 4 < ∑ i, w i) (ha : Holds v w a χ A)
    (h0 : 0 ∉ A) (hl : A.card ≤ 1) : False := by
  by_cases he : Cap v w 1
  · exact one hw hn he (by linarith) ha h0 hl
  unfold Cap at he; push Not at he
  obtain ⟨p,q,h,hp⟩ := he
  have hs := h.trim_step hw hn hp
  obtain ⟨b,hb⟩ := hs.shift ha
  obtain ⟨x,hx⟩ := cover_three hs.left hn (by linarith [hs.total]) (hc.sub fun i => (hs.1 i).1) b
  have eq := card_le_one.mp hl _ (hb x hx).2 _ (hb x hx).1
  have hz : χ p = 0 := by simpa using eq
  have hh : (A.card:ℝ) ≤ 1 := by exact_mod_cast hl
  linarith [h.count hw hn hp.le hz ha h0,side_bound hw v p,hc p q h]

omit [Finite G] in
def periods (A : Finset G) : AddSubgroup G where
  carrier := {d | ∀ x, x ∈ A ↔ x+d ∈ A}
  zero_mem' := fun x => by rw [add_zero]
  add_mem' := by
    intro d e hd he x
    rw [← add_assoc]; exact (hd x).trans (he (x+d))
  neg_mem' := by
    intro d hd x
    simpa using (hd (x + -d)).symm

omit [Finite G] in
theorem period_mem {d : G} (he : ∀ x ∈ A, x+d ∈ A) : d ∈ periods A := by
  classical
  have eq : A.image (·+d) = A := eq_of_subset_of_card_le
    (image_subset_iff.mpr he) (card_image_of_injective _ (add_left_injective d)).ge
  intro x
  refine ⟨he x,fun h => ?_⟩
  rw [← eq] at h
  obtain ⟨y,hy,he⟩ := mem_image.mp h
  exact add_right_cancel he ▸ hy

theorem two (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hc : Cap v w 2) (hm : 4 < ∑ i, w i) (ht : Active v w χ)
    (ha : Holds v w a χ A) (h0 : 0 ∉ A) (hl : A.card ≤ 2) : False := by
  classical
  by_cases hr : Rigid A
  · exact Pair.impossible ⟨hw,hn,hc,hm,ht,ha,h0,hl,hr⟩
  unfold Rigid at hr; push Not at hr
  obtain ⟨d,hd,nd⟩ := hr
  obtain ⟨x,hx⟩ := cover_three hw hn (by linarith) hc a
  let f := QuotientAddGroup.mk' (periods A)
  have hz : f d = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (period_mem hd)
  have hne : (A.image f).card < A.card := by
    refine card_image_le.lt_of_ne fun e => nd ?_
    have h := card_image_iff.mp e (hd _ (ha _ hx)) (ha _ hx) (by rw [map_add,hz,add_zero])
    simpa using h
  have avoid : 0 ∉ A.image f := by
    intro h
    obtain ⟨g,hg,he⟩ := mem_image.mp h
    have mem : g ∈ periods A := (QuotientAddGroup.eq_zero_iff _).mp he
    exact h0 ((mem 0).mpr (by simpa using hg))
  exact one_wide hw hn hc hm (χ := f.comp χ) (a := a)
    (fun p hp => mem_image_of_mem f (ha p hp)) avoid (by omega)

theorem three (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hc : Cap v w 2) (hm : 5 < ∑ i, w i) (ht : Active v w χ)
    (ha : Holds v w a χ A) (h0 : 0 ∉ A) (hl : A.card ≤ 3) (hr : Rigid A) : False := by
  have ex : ∃ p u, Step v w u p ∧ χ p ≠ 0 := by
    by_cases h : Cap v w 1
    · exact light_shift hw hn h (by linarith) ha h0 (by
        have hh : (A.card:ℝ) ≤ 3 := by exact_mod_cast hl
        linarith)
    unfold Cap at h; push Not at h
    obtain ⟨p,q,f,hp⟩ := h
    exact ⟨p,_,f.trim_step hw hn hp,ht p q f hp⟩
  obtain ⟨p,u,h,he⟩ := ex
  obtain ⟨B,hz,hc',b,hb⟩ := h.lower ha h0 hr he
  exact two h.left hn (hc.sub fun i => (h.1 i).1) (by linarith [h.total])
    (ht.sub fun i => (h.1 i).1) hb hz (by omega)

theorem marks (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hc : Cap v w 2) (hm : (A.card:ℝ)+2 < ∑ i, w i)
    (ha : Holds v w a χ A) (h0 : 0 ∉ A) (hl : A.card = 2 ∨ A.card = 3)
    (hr : Rigid A) (hk : ∀ p q, Frame p q → χ p = 0 → (A.card:ℝ)+1 < breadth v w p) :
    False := by
  have ht : Active v w χ := fun p q h hp hz =>
    (hk p q h hz).not_ge (h.count hw hn hp.le hz ha h0)
  rcases hl with hl|hl <;> norm_num [hl] at hm
  · exact two hw hn hc hm ht ha h0 hl.le
  exact three hw hn hc hm ht ha h0 hl.le hr

end UniformCount.Center
