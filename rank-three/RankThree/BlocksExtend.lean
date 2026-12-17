module

public import RankThree.Blocks

/-! Extend a partial packing to near-maximal length while preserving exclusions. -/

public section
namespace RankThree

open Finset
variable {ι H : Type} [AddCommMonoid H] [DecidableEq ι]
  {p q A m : ℕ} {y : ι → H} {S T : Finset ι} {B C : Finset (Finset ι)}

omit [DecidableEq ι] in
theorem BlockPacking.enlarge (hB : BlockPacking p y S B) (hST : S ⊆ T) :
    BlockPacking p y T B where
  disjoint := hB.disjoint
  subset t ht := (hB.subset t ht).trans hST
  size := hB.size
  zero := hB.zero

theorem BlockPacking.join (hB : BlockPacking p y S B)
    (hC : BlockPacking p y (S \ B.biUnion id) C) :
    BlockPacking p y S (B ∪ C) where
  disjoint := by
    rw [coe_union, Set.pairwiseDisjoint_union]
    exact ⟨hB.disjoint, hC.disjoint, fun i hi j hj _ =>
      disjoint_sdiff.mono (subset_biUnion_of_mem id hi) (hC.subset j hj)⟩
  subset t ht := (mem_union.mp ht).elim (hB.subset t)
    fun hc => (hC.subset t hc).trans sdiff_subset
  size t ht := (mem_union.mp ht).elim (hB.size t) (hC.size t)
  zero t ht := (mem_union.mp ht).elim (hB.zero t) (hC.zero t)

theorem BlockPacking.extend (hp : 0 < p) (hB : BlockPacking p y S B)
    (hAD : ∀ U : Finset ι, A*p ≤ U.card → ∃ t ⊆ U, t.card = p ∧ ∑ i ∈ t, y i = 0) :
    ∃ C, B ⊆ C ∧ BlockPacking p y S C ∧ (S \ C.biUnion id).card < A*p := by
  obtain ⟨C, hC, hrem⟩ := pack_blocks hp y hAD (S \ B.biUnion id)
  refine ⟨B ∪ C, subset_union_left, hB.join hC, ?_⟩
  rw [union_biUnion]
  rw [sdiff_sdiff_left] at hrem
  exact hrem

/-- A short remainder and a budget of m·p excluded positions cost fewer than A+m blocks. -/
theorem BlockPacking.near_full (hB : BlockPacking p y S B)
    (hS : q*p ≤ S.card + m*p) (hrem : (S \ B.biUnion id).card < A*p) :
    q < B.card + A + m := by
  apply Nat.lt_of_mul_lt_mul_right (a := p)
  rw [Nat.add_mul, Nat.add_mul]
  have := hB.count
  omega

theorem pack_avoiding (hp : 0 < p) (y : ι → H)
    (hAD : ∀ U : Finset ι, A*p ≤ U.card → ∃ t ⊆ U, t.card = p ∧ ∑ i ∈ t, y i = 0)
    (hS : q*p ≤ S.card) (hT : T.card ≤ m*p) :
    ∃ B, BlockPacking p y (S \ T) B ∧ q < B.card + A + m := by
  obtain ⟨B, hB, hrem⟩ := pack_blocks hp y hAD (S \ T)
  refine ⟨B, hB, hB.near_full ?_ hrem⟩
  exact hS.trans (card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hT _))

end RankThree
