module

public import UniformCount.CenterTrim
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! In the rigid two-mark case trimming any two distinct heavy
directions leaves an empty translate. A third heavy direction is
therefore narrow. Using all three choices gives a unimodular triangle. -/

@[expose] public section
noncomputable section
namespace UniformCount.Center
open Finset
open Planar (Point)

variable {I G : Type} [Fintype I] [AddCommGroup G]
  {v : I → Point} {w : I → ℝ} {p q r s : Point} {a : Vec}
  {χ : Point →+ G} {A : Finset G}

def Heavy (v : I → Point) (w : I → ℝ) (p : Point) :=
  (∃ q, Frame p q) ∧ 1 < mass v w p

structure Pair (v : I → Point) (w : I → ℝ) (a : Vec) (χ : Point →+ G) (A : Finset G) : Prop where
  hw : ∀ i, 0 ≤ w i
  hn : ∀ i, v i ≠ 0
  hc : Cap v w 2
  wt : 4 < ∑ i, w i
  active : Active v w χ
  holds : Holds v w a χ A
  avoid : 0 ∉ A
  small : A.card ≤ 2
  rigid : Rigid A

namespace Pair
variable (H : Pair v w a χ A)
include H

theorem twice (hp : Heavy v w p) (hr : Heavy v w r) (hd : det p r ≠ 0) :
    ∃ u, (∀ i, 0 ≤ u i) ∧ (2 < ∑ i, u i) ∧ (∃ b, ∀ x, ¬Hit v u b x) ∧
      mass v u p = mass v w p-1 ∧ mass v u r = mass v w r-1 ∧
      ∀ s t, Frame s t → det p s ≠ 0 → det r s ≠ 0 → mass v u s = mass v w s := by
  obtain ⟨q,f⟩ := hp.1
  obtain ⟨s,g⟩ := hr.1
  have h := f.trim_step H.hw H.hn hp.2
  obtain ⟨B,_,hl,b,hb⟩ := h.lower H.holds H.avoid H.rigid (H.active p q f hp.2)
  have e : mass v (w-trim v w p) r = mass v w r := g.trim_other H.hn hd
  have he := hr.2.trans_eq e.symm
  have h' := g.trim_step h.left H.hn he
  obtain ⟨d,hd'⟩ := h'.shift hb
  refine ⟨_,h'.left,by linarith [H.wt,h.total,h'.total],⟨d,fun x hx => ?_⟩,?_,?_,
    fun l t k k₁ k₂ => (k.trim_other H.hn k₂).trans (k.trim_other H.hn k₁)⟩
  · have le : B.card ≤ 1 := by have := H.small; omega
    have eq := card_le_one.mp le _ (hd' x hx).2 _ (hd' x hx).1
    exact H.active r s g hr.2 (by simpa using eq)
  · exact (f.trim_other H.hn (det_rev hd)).trans (trim_mass hp.2)
  rw [trim_mass he,e]

theorem third (hp : Heavy v w p) (hr : Heavy v w r) (hd : det p r ≠ 0) :
    ∃ s, Heavy v w s ∧ det p s ≠ 0 ∧ det r s ≠ 0 := by
  obtain ⟨u,hu,hm,⟨b,hb⟩,ep,er,he⟩ := H.twice hp hr hd
  have narrow : ¬∀ s t, Frame s t → 1 < mass v u s → 1 ≤ breadth v u s := by
    intro hh
    obtain ⟨x,hx⟩ := wide_cover hu H.hn hm hh b
    exact hb x hx
  push Not at narrow
  obtain ⟨s,t,h,hs,_⟩ := narrow
  obtain ⟨q,f⟩ := hp.1
  obtain ⟨l,g⟩ := hr.1
  have np : det p s ≠ 0 := by
    intro e
    have e' : mass v u s = mass v u p := by unfold mass; rw [f.same e h.ne]
    linarith [H.hc p q f]
  have nr : det r s ≠ 0 := by
    intro e
    have e' : mass v u s = mass v u r := by unfold mass; rw [g.same e h.ne]
    linarith [H.hc r l g]
  exact ⟨s,⟨⟨t,h⟩,hs.trans_eq (he s t h np nr)⟩,np,nr⟩

theorem limit (hp : Heavy v w p) (hr : Heavy v w r) (hs : Heavy v w s)
    (hd : det p r ≠ 0) (e : det p s ≠ 0) (e' : det r s ≠ 0)
    (le : mass v w s ≤ mass v w p) : |det s p| ≤ 1 := by
  by_contra! h
  obtain ⟨q,f⟩ := hp.1
  obtain ⟨t,g⟩ := hs.1
  obtain ⟨u,hu,hm,⟨b,hb⟩,ep,_,he⟩ := H.twice hp hr hd
  have eq := he s t g e e'
  have hw : 1 ≤ breadth v u s := by linarith [f.extra hu H.hn h]
  obtain ⟨x,hx⟩ := g.hit hu H.hn (hs.2.trans_eq eq.symm).le hw b
  exact hb x hx

theorem unit (hp : Heavy v w p) (hr : Heavy v w r) (hs : Heavy v w s)
    (hd : det p r ≠ 0) (e : det p s ≠ 0) (e' : det r s ≠ 0) : |det p s| ≤ 1 := by
  rcases le_total (mass v w p) (mass v w s) with h|h
  · exact H.limit hs hr hp (det_rev e') (det_rev e) (det_rev hd) h
  rw [det_swap,abs_neg]; exact H.limit hp hr hs hd e e' h

theorem three (f : Frame p q) (hp : 1 < mass v w p) (hq : 1 < mass v w q)
    (hd : 1 < mass v w (p+q)) : False := by
  classical
  obtain ⟨x,hx,hy,hz⟩ := f.three_hits H.hw H.hn hp.le hq.le hd.le a
  have nx := H.active _ _ f hp
  have ny := H.active _ _ f.flip hq
  have nz := H.active _ _ f.diagonal hd
  have ne : χ x ≠ χ (x+(p+q)) := by simpa using nz
  have two : A = {χ x,χ (x+(p+q))} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset (H.holds x hx) (singleton_subset_iff.mpr (H.holds _ hy)))
    (by rw [card_pair ne]; exact H.small))
  rcases hz with hz|hz
  · have hh := H.holds _ hz
    rw [two,mem_insert,mem_singleton,← add_assoc x p q] at hh
    rcases hh with hh|hh
    · exact nx (by simpa using hh)
    exact ny (by simpa using hh.symm)
  have hh := H.holds _ hz
  rw [two,mem_insert,mem_singleton,add_comm p q,← add_assoc] at hh
  rcases hh with hh|hh
  · exact ny (by simpa using hh)
  exact nx (by simpa using hh.symm)

theorem oriented (hp : Heavy v w p) (hr : Heavy v w r) (hs : Heavy v w s)
    (f : Frame p r) (e : det p s ≠ 0) (e' : det r s ≠ 0) : False := by
  have hd : det p r ≠ 0 := by rw [show det p r = 1 from f]; decide
  rcases f.choice (H.unit hp hr hs hd e e') (H.unit hr hp hs (det_rev hd) e' e) e e' with
    eq|eq|eq|eq
  · exact H.three f hp.2 hr.2 (eq ▸ hs.2)
  · exact H.three f hp.2 hr.2 (by simpa only [eq,mass_neg] using hs.2)
  · exact H.three f.flip hr.2 (by simpa using hp.2) (eq ▸ hs.2)
  exact H.three f.flip hr.2 (by simpa using hp.2) (by simpa only [eq,mass_neg] using hs.2)

theorem unique (hp : Heavy v w p) (hr : Heavy v w r) : det p r = 0 := by
  by_contra hd
  obtain ⟨s,hs,e,e'⟩ := H.third hp hr hd
  have hu := H.unit hp hs hr e hd (det_rev e')
  rw [abs_le] at hu
  rcases show det p r = 1 ∨ det p r = -1 by omega with h|h
  · exact H.oriented hp hr hs h e e'
  exact H.oriented hr hp hs (by unfold Frame; rw [det_swap,h,neg_neg]) e' e

theorem impossible [Finite G] : False := by
  by_cases hl : Cap v w 1
  · obtain ⟨p,u,h,he⟩ := light_shift H.hw H.hn hl (by linarith [H.wt]) H.holds H.avoid
      (by have hh : (A.card:ℝ) ≤ 2 := by exact_mod_cast H.small
          linarith [H.wt])
    obtain ⟨B,h0,hc,b,hb⟩ := h.lower H.holds H.avoid H.rigid he
    exact one h.left H.hn (hl.sub fun i => (h.1 i).1) (by linarith [H.wt,h.total]) hb h0
      (by have := H.small; omega)
  unfold Cap at hl; push Not at hl
  obtain ⟨p,q,f,hp⟩ := hl
  have h := f.trim_step H.hw H.hn hp
  obtain ⟨B,h0,hc,b,hb⟩ := h.lower H.holds H.avoid H.rigid (H.active p q f hp)
  exact one h.left H.hn (f.trim_cap H.hw H.hn H.hc hp
    fun r s g hr => H.unique ⟨⟨q,f⟩,hp⟩ ⟨⟨s,g⟩,hr⟩)
    (by linarith [H.wt,h.total]) hb h0 (by have := H.small; omega)

end Pair

end UniformCount.Center
