module

public import UniformCount.HullVertex
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! In a plane the shortest ray representatives have distinct nonzero
parities in the lattice generated there. In space, a parity shared by
two rays forces a second parity confined to their plane. -/

public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {n : ℕ}
  {g : (I → ℤ) → ParityVector n} {z : I → I → ℤ}

theorem Vertex.no_pair (h : Vertex y) (ha : Apart y) (hg : Halves y g)
    (hz : ∀ i, Ray y i (z i)) {i j} (hne : i ≠ j) (he : g (z i) = g (z j)) :
    ¬ExposedPair y i j := by
  obtain ⟨t,ht,hi⟩ := (hz i).counts
  obtain ⟨s,hs,hj⟩ := (hz j).counts
  have hi' := add_pos_of_pos_of_nonneg hi (hs.1 i)
  have hj' := add_pos_of_nonneg_of_pos (ht.1 j) hj
  exact fun hp => h.block ha hg he ht hs hne hi' hj' (hp.interior hi' hj')

theorem plane_pair (ha : Apart y) (a : XYZ) (ha' : a ≠ 0)
    (hp : ∀ i, ∑ l, a l*y i l = 0) {i j} (hne : i ≠ j) : ExposedPair y i j := by
  apply plane_exposed (ha i j hne)
  intro k
  by_contra hd
  obtain ⟨l,hl⟩ := Function.ne_iff.mp ha'
  obtain ⟨r,s,t,ht⟩ := resolve_three hd (Pi.single l 1)
  have H : ∑ m, (a m:ℝ)*((Pi.single l 1 : XYZ) m : ℝ) = 0 := by
    have hh (i) : ∑ m, (a m:ℝ)*(y i m:ℝ) = 0 := by exact_mod_cast hp i
    simp_rw [ht,mul_add,sum_add_distrib,mul_left_comm _ r,mul_left_comm _ s,
      mul_left_comm _ t,← mul_sum,hh,mul_zero,add_zero]
  simp [Pi.single_apply,mul_ite] at H
  exact hl H

theorem Vertex.plane (h : Vertex y) (ha : Apart y) (hn : ∀ i, y i ≠ 0)
    (a : XYZ) (ha' : a ≠ 0) (hp : ∀ i, ∑ l, a l*y i l = 0) : Fintype.card I ≤ 3 := by
  classical
  obtain ⟨g,hg⟩ := colors_plane a ha' hp
  choose z hz h0 using fun i => hg.ray i (hn i)
  have inj : Function.Injective (g ∘ z) := by
    intro i j he
    by_contra hne
    apply h.no_pair ha hg hz hne he
    exact plane_pair ha a ha' hp hne
  have hh : univ.image (g ∘ z) ⊆ (univ : Finset (ParityVector 2)).erase 0 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨h0 i,mem_univ _⟩
  have le := card_le_card hh
  rw [card_image_of_injective _ inj,card_univ,card_erase_of_mem (mem_univ _),card_univ] at le
  simpa [ParityVector,Fintype.card_fun,ZMod.card] using le

theorem Vertex.plane_set (h : Vertex y) (ha : Apart y) (hn : ∀ i, y i ≠ 0)
    {i j : I} (hne : i ≠ j) (S : Finset I)
    (hp : ∀ k ∈ S, triple (y i) (y j) (y k) = 0) : S.card ≤ 3 := by
  simpa using (h.restrict S).plane (ha.restrict S) (fun k => hn k) _ (normal_ne (ha i j hne))
    (fun k => hp k k.property)

end UniformCount.Columns
