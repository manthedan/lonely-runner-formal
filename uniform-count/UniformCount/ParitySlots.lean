module

public import UniformCount.HullSector
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A mixed point of a new parity confines every ray of that parity
to the plane of the endpoints. For every repeated parity we can find
such a point whose parity is missing from the list. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {g : (I → ℤ) → ParityVector 3}
  {z : I → I → ℤ}

structure Slots (y : I → XYZ) (g : (I → ℤ) → ParityVector 3) (z : I → I → ℤ) : Prop where
  hv : Vertex y
  hn : ∀ i, y i ≠ 0
  inj : Function.Injective y
  hg : ExactParity y g
  hz : ∀ i, eval y (z i) = y i

namespace Slots

variable (H : Slots y g z) {i j k : I} {a b : I → ℤ}
include H

theorem apart : Apart y := H.hv.apart H.hn H.inj

theorem ray (i) : Ray y i (z i) := ⟨1,one_pos,le_rfl,by simp [H.hz]⟩

theorem mid {i j} (e : g (z i) = g (z j)) :
    ∃ c, eval y c + eval y c = y i + y j := by
  obtain ⟨c,hc⟩ := H.hg.same _ _ e
  exact ⟨c,by rwa [H.hz,H.hz] at hc⟩

theorem mid_ne (hne : i ≠ j) (he : eval y a + eval y a = y i + y j) : eval y a ≠ 0 := by
  intro hz
  rw [hz,add_zero] at he
  apply H.apart i j hne
  rw [show y j = -y i from eq_neg_of_add_eq_zero_right he.symm]
  intro _ _; simp; ring

theorem partners (hne : i ≠ j) (h : Mixed y i j a) :
    ∃ S : Finset I, S.card ≤ 3 ∧ i ∈ S ∧ j ∈ S ∧
      (∀ l ∈ S, triple (y i) (y j) (y l) = 0) ∧
      (∀ k, g a = g (z k) → k ∈ S) ∧
      (∀ k l b, Mixed y k l b → g a = g b → k ∈ S ∧ l ∈ S) := by
  classical
  let S := univ.filter fun l => triple (y i) (y j) (y l) = 0
  have mem (b) (he : g a = g b) (t) (ht : HullPoint y b t) (k) (hk : 0 < t k) : k ∈ S :=
    mem_filter.mpr ⟨mem_univ _,h.confined H.hv H.apart H.hg hne he ht hk⟩
  have mate (k l b) (hb : Mixed y k l b) (he : g a = g b) : k ∈ S ∧ l ∈ S := by
    obtain ⟨t,ht,hk,hl⟩ := hb
    exact ⟨mem _ he t ht _ hk,mem _ he t ht _ hl⟩
  have flat (l) (hl : l ∈ S) := (mem_filter.mp hl).2
  refine ⟨S,H.hv.plane_set H.apart H.hn hne S flat,(mate i j a h rfl).1,(mate i j a h rfl).2,
    flat,fun k he => ?_,mate⟩
  obtain ⟨t,ht,hk⟩ := (H.ray k).counts
  exact mem _ he t ht k hk

theorem unused (hne : i ≠ j) (he : g (z i) = g (z j)) :
    ∃ a, Mixed y i j a ∧ g a ≠ 0 ∧ ∀ k, g a ≠ g (z k) := by
  classical
  obtain ⟨c,hc⟩ := H.mid he
  by_cases h0 : g (z i) = 0
  · obtain ⟨a,ha,ha0⟩ := (mid_mixed hc).odd H.hg (H.mid_ne hne hc)
    by_cases h : ∀ k, g a ≠ g (z k)
    · exact ⟨a,ha,ha0,h⟩
    push Not at h
    obtain ⟨k,hk⟩ := h
    have ne : y i+y j ≠ y k := by
      intro e
      apply ha0
      rw [hk,← H.hg.1.1]
      exact H.hg.2 _ _ c (by rw [hc,e,H.hz,map_zero,add_zero])
    obtain ⟨t,ht,_⟩ := (H.ray k).counts
    obtain ⟨b,hb,hb0,hbk⟩ := (mid_mixed hc).another H.hg ht
      (by rw [H.hz]; exact H.hv.sum_ray H.hn H.inj hne ne hc)
    refine ⟨b,hb,hb0,fun l hl => ?_⟩
    obtain ⟨S,hs,hi,hj,flat,has,_⟩ := H.partners hne ha
    have hh := has k hk
    have hll : triple (y i) (y j) (y l) = 0 := by
      obtain ⟨U,_,_,_,hf,hu,_⟩ := H.partners hne hb
      exact hf l (hu l hl)
    let T := insert l S
    have le := H.hv.plane_set H.apart H.hn hne T (fun m hm => by
      rcases mem_insert.mp hm with rfl | hm
      · exact hll
      exact flat m hm)
    have sub : ({i,j,k,l} : Finset I) ⊆ T := by simp [insert_subset_iff,T,hi,hj,hh]
    have diff (u v) (h : g (z u) ≠ g (z v)) : u ≠ v := fun e => h (by rw [e])
    have h1 : g (z j) = 0 := he.symm.trans h0
    have h2 : g (z k) ≠ 0 := hk ▸ ha0
    have h3 : g (z l) ≠ 0 := hl ▸ hb0
    have h4 : g (z l) ≠ g (z k) := hl ▸ hbk
    have lt := (card_le_card sub).trans le
    simp [hne,diff i k (by rw [h0]; exact Ne.symm h2),diff i l (by rw [h0]; exact Ne.symm h3),
      diff j k (by rw [h1]; exact Ne.symm h2),diff j l (by rw [h1]; exact Ne.symm h3),
      diff k l (Ne.symm h4)] at lt
  obtain ⟨a,ha,ha0,hne'⟩ := H.hg.1.between (H.apart i j hne) (H.ray i) (H.ray j) he
  refine ⟨a,ha.counts,ha0,fun k hk => ?_⟩
  obtain ⟨S,_,hi,hj,hf,hs,_⟩ := H.partners hne ha.counts
  have hik : i ≠ k := fun e => hne' (by rw [e]; exact hk)
  have hjk : j ≠ k := fun e => hne' (hk.trans (by rw [← e,he]))
  have hT := H.hg.odd_plane H.hv H.apart H.hz hne he {i,j,k} (by simp) (by simp)
    (by intro l hl; simp at hl; rcases hl with rfl|rfl|rfl
        · exact h0
        · exact he ▸ h0
        exact hk ▸ ha0)
    (by intro l hl; apply hf; exact (show ({i,j,k} : Finset I) ⊆ S by simp [insert_subset_iff,hi,hj,hs k hk]) hl)
  simp [hne,hik,hjk] at hT

end Slots
end UniformCount.Columns
