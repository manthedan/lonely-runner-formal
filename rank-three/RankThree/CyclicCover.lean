module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-! Subset sums on a line. A nonzero term increases the number of
attained residues by at least one until all residues are attained. -/

public section
namespace RankThree
open Finset
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem cyclic_count (a : ι → ZMod p) (S : Finset ι) (ha : ∀ i ∈ S, a i ≠ 0) :
    min p (S.card + 1) ≤ (S.powerset.image (fun U => ∑ i ∈ U, a i)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    specialize ih (fun j hj => ha j (mem_insert_of_mem hj))
    let T := S.powerset.image (fun U => ∑ j ∈ U, a j)
    have hT : T.Nonempty := ⟨0, mem_image.mpr ⟨∅, by simp, sum_empty⟩⟩
    have hstep : {a i, 0} + T ⊆
        (insert i S).powerset.image (fun U => ∑ j ∈ U, a j) := by
      intro t ht
      obtain ⟨x, hx, z, hz, rfl⟩ := mem_add.mp ht
      obtain ⟨U, hU, rfl⟩ := mem_image.mp hz
      have hs := mem_powerset.mp hU
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_image.mpr ⟨insert i U, mem_powerset.mpr (insert_subset_insert i hs),
          sum_insert fun h => hi (hs h)⟩
      · rw [mem_singleton.mp hx, zero_add]
        exact mem_image.mpr ⟨U, mem_powerset.mpr (hs.trans (subset_insert i S)), rfl⟩
    have hd := ZMod.cauchy_davenport (Fact.out : p.Prime) (insert_nonempty (a i) {0}) hT
    rw [card_pair (ha i (mem_insert_self _ _))] at hd
    rw [card_insert_of_notMem hi]
    change min p (S.card + 1) ≤ T.card at ih
    exact le_trans (by omega) (hd.trans (card_le_card hstep))

theorem cyclic_cover (a : ι → ZMod p) (S : Finset ι) (ha : ∀ i ∈ S, a i ≠ 0)
    (hs : p-1 ≤ S.card) : ∀ t : ZMod p, ∃ U ⊆ S, ∑ i ∈ U, a i = t := by
  let T := S.powerset.image (fun U => ∑ i ∈ U, a i)
  have ht : min p (S.card + 1) ≤ T.card := cyclic_count a S ha
  have hu := T.card_le_univ
  rw [ZMod.card] at hu
  have he : T = univ := eq_univ_of_card _ (by rw [ZMod.card]; omega)
  intro t
  obtain ⟨U, hU, hz⟩ := mem_image.mp (show t ∈ T from he.symm ▸ mem_univ _)
  exact ⟨U, mem_powerset.mp hU, hz⟩

theorem cyclic_almost_cover (a : ι → ZMod p) (S : Finset ι) (ha : ∀ i ∈ S, a i ≠ 0)
    (hs : p-2 ≤ S.card) : ∃ r : ZMod p, ∀ t : ZMod p, t ≠ r →
      ∃ U ⊆ S, ∑ i ∈ U, a i = t := by
  let T := S.powerset.image (fun U => ∑ i ∈ U, a i)
  have ht : min p (S.card + 1) ≤ T.card := cyclic_count a S ha
  have hc : Tᶜ.card ≤ 1 := by rw [card_compl, ZMod.card]; omega
  obtain ⟨r, hr⟩ : ∃ r, ∀ z ∈ Tᶜ, z = r := by
    rcases Tᶜ.eq_empty_or_nonempty with h | ⟨r, hr⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨r, fun z hz => card_le_one.mp hc z hz r hr⟩
  refine ⟨r, fun t ht => ?_⟩
  have hm : t ∈ T := notMem_compl.mp fun h => ht (hr t h)
  obtain ⟨U, hU, hz⟩ := mem_image.mp hm
  exact ⟨U, mem_powerset.mp hU, hz⟩

theorem cyclic_partition [DecidableEq ι] (S : Finset ι) (hs : 2*p-1 ≤ S.card) :
    ∃ B C : Finset ι, ∃ j ∈ S, B ⊆ S ∧ C ⊆ S ∧ Disjoint B C ∧
      j ∉ B ∧ j ∉ C ∧ B.card = p-1 ∧ C.card = p-1 := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨B, hB, hb⟩ := exists_subset_card_eq (s := S) (n := p-1) (by omega)
  obtain ⟨C, hC, hc⟩ := exists_subset_card_eq (s := S \ B) (n := p-1)
    (by rw [card_sdiff_of_subset hB]; omega)
  obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card
    (s := B ∪ C) (t := S) (by have := card_union_le B C; omega)
  exact ⟨B, C, j, hj, hB, hC.trans sdiff_subset, disjoint_sdiff.mono_right hC,
    fun h => hj' (mem_union_left _ h), fun h => hj' (mem_union_right _ h), hb, hc⟩

end RankThree
