module

public import RankThree.Lower

/-! Disjoint packings of zero sums of length p, with arbitrary exclusions. -/

@[expose] public section
namespace RankThree

open Finset
variable {ι H : Type} [AddCommMonoid H] {p A : ℕ}

/-- A family of disjoint projected zero sums, all of the same length. -/
structure BlockPacking (p : ℕ) (y : ι → H) (S : Finset ι) (B : Finset (Finset ι)) : Prop where
  disjoint : (↑B : Set (Finset ι)).PairwiseDisjoint id
  subset : ∀ t ∈ B, t ⊆ S
  size : ∀ t ∈ B, t.card = p
  zero : ∀ t ∈ B, ∑ i ∈ t, y i = 0

variable {y : ι → H} {S : Finset ι} {B C : Finset (Finset ι)}

theorem BlockPacking.restrict (h : BlockPacking p y S B) (hC : C ⊆ B) :
    BlockPacking p y S C where
  disjoint := Set.Pairwise.mono (coe_subset.mpr hC) h.disjoint
  subset t ht := h.subset t (hC ht)
  size t ht := h.size t (hC ht)
  zero t ht := h.zero t (hC ht)

variable [DecidableEq ι]

theorem BlockPacking.covered (h : BlockPacking p y S B) : B.biUnion id ⊆ S :=
  biUnion_subset.mpr h.subset

theorem BlockPacking.covered_card (h : BlockPacking p y S B) :
    (B.biUnion id).card = B.card * p := by
  rw [card_biUnion h.disjoint]
  simp only [id_eq]
  rw [sum_congr rfl h.size, sum_const, smul_eq_mul]

theorem BlockPacking.count (h : BlockPacking p y S B) :
    (S \ B.biUnion id).card + B.card * p = S.card := by
  rw [← h.covered_card, card_sdiff_add_card_eq_card h.covered]

theorem BlockPacking.covered_zero (h : BlockPacking p y S B) :
    ∑ i ∈ B.biUnion id, y i = 0 := by
  rw [sum_biUnion h.disjoint]
  exact sum_eq_zero h.zero

/-- Greedy packing within S. Positions outside S may be reserved for other uses. -/
theorem pack_blocks (hp : 0 < p) (y : ι → H)
    (hAD : ∀ S : Finset ι, A*p ≤ S.card → ∃ t ⊆ S, t.card = p ∧ ∑ i ∈ t, y i = 0)
    (S : Finset ι) :
    ∃ B, BlockPacking p y S B ∧ (S \ B.biUnion id).card < A*p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases lt_or_ge S.card (A*p) with hs | hs
    · exact ⟨∅, ⟨by simp, by simp, by simp, by simp⟩, by simpa⟩
    obtain ⟨t, ht, he, hz⟩ := hAD S hs
    obtain ⟨B, hB, hrest⟩ := ih (S \ t) (sdiff_ssubset ht (card_pos.mp (he.symm ▸ hp)))
    refine ⟨insert t B, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hB.disjoint, fun u hu _ => disjoint_sdiff.mono_right (hB.subset u hu)⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ht
      · exact (hB.subset u hu).trans sdiff_subset
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact he
      · exact hB.size u hu
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hz
      · exact hB.zero u hu
    · rw [biUnion_insert]
      rw [sdiff_sdiff_left] at hrest
      exact hrest

end RankThree
