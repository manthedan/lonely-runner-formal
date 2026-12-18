module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

/-! Two sets of restricted sums of density greater than one half suffice.
Unused positions supply the missing length before solving for the desired sum. -/
public section
namespace UniformCount
open Finset

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem two_halves (a : ι → G) (S : Finset ι) (p : ℕ) (hs : 3*p ≤ S.card)
    (h : ∀ U ⊆ S, S.card ≤ U.card + p →
      ∃ T ⊆ U, T.card ≤ p ∧ ∃ k ≤ p / 2, Fintype.card G <
        2 * ((T.powersetCard k).image (fun s => ∑ i ∈ s, a i)).card) :
    ∃ t ⊆ S, t.card = p ∧ ∑ i ∈ t, a i = 0 := by
  obtain ⟨A, hA, ha, k, hk, hX⟩ := h S (Subset.refl _) (by omega)
  obtain ⟨B, hB, hb, l, hl, hY⟩ := h (S \ A) sdiff_subset (by
    have := le_card_sdiff A S
    omega)
  obtain ⟨C, hC, hc⟩ := exists_subset_card_eq (s := S \ (A ∪ B)) (n := p-k-l) (by
    have := card_union_le A B
    have := le_card_sdiff (A ∪ B) S
    omega)
  let X := (A.powersetCard k).image (fun s => ∑ i ∈ s, a i)
  let Y := (B.powersetCard l).image (fun s => ∑ i ∈ s, a i)
  let f : G → G := fun y => -(∑ i ∈ C, a i) - y
  have hf : Function.Injective f := fun _ _ hxy => sub_right_injective hxy
  have hne : (X ∩ Y.image f).Nonempty := by
    apply card_pos.mp
    have h1 := card_union_add_card_inter X (Y.image f)
    rw [card_image_of_injective Y hf] at h1
    have h2 := card_le_univ (X ∪ Y.image f)
    change Fintype.card G < 2 * X.card at hX
    change Fintype.card G < 2 * Y.card at hY
    omega
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hx, hy⟩ := mem_inter.mp hx
  obtain ⟨s, hs', rfl⟩ := mem_image.mp hx
  obtain ⟨y, hy, he⟩ := mem_image.mp hy
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
  obtain ⟨hsA, hsk⟩ := mem_powersetCard.mp hs'
  obtain ⟨htB, htl⟩ := mem_powersetCard.mp ht
  have hd : Disjoint s t := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp (hB (htB hj))).2 (hsA hi)
  have hd' : Disjoint (s ∪ t) C := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp (hC hj)).2 (union_subset_union hsA htB hi)
  refine ⟨s ∪ t ∪ C, union_subset (union_subset (hsA.trans hA)
    ((htB.trans hB).trans sdiff_subset)) (hC.trans sdiff_subset), ?_, ?_⟩
  · rw [card_union_of_disjoint hd', card_union_of_disjoint hd, hsk, htl, hc]
    omega
  · rw [sum_union hd', sum_union hd, ← he]
    simp [f]

end UniformCount
