module

public import RankThree.TargetModel
public import Mathlib.Algebra.Field.ZMod

/-! Linear labels on a prime cycle. With arbitrary abelian coefficients,
it suffices that the label sums are constant on sufficiently many fibers. -/

public section
namespace RankThree
open Finset Module
variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {H : Type} [AddCommGroup H]

/-- Compare representations on a block of p−1 positions by completing
them to a specified fiber in the complementary block. -/
theorem fiber_hom (S : Finset ι) (T : Finset (ZMod p)) (a : ι → ZMod p)
    (v : ι → H) (ha : ∀ i ∈ S, a i ≠ 0) (hs : p+1 ≤ S.card)
    (ht : 2*p ≤ S.card + T.card) (ht0 : 0 ∈ T)
    (hv : ∀ I ⊆ S, ∀ J ⊆ S, (∑ i ∈ I, a i) ∈ T →
      (∑ i ∈ I, a i) = ∑ i ∈ J, a i → (∑ i ∈ I, v i) = ∑ i ∈ J, v i) :
    ∃ χ : ZMod p →+ H, ∀ i ∈ S, v i = χ (a i) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨B, hB, hb⟩ := exists_subset_card_eq (s := S.erase j) (n := p-1)
    (by rw [card_erase_of_mem hj]; omega)
  let C := S.erase j \ B
  have hC : C ⊆ S := sdiff_subset.trans (erase_subset j S)
  have hBS := hB.trans (erase_subset j S)
  have hBC : Disjoint B C := disjoint_sdiff
  have hc : p ≤ C.card + T.card := by
    unfold C
    rw [card_sdiff_of_subset hB, card_erase_of_mem hj]
    omega
  choose R hr he using cyclic_cover a B (fun i hi => ha i (hBS hi)) hb.ge
  let F := fun t => ∑ i ∈ R t, v i
  have agree (U : Finset ι) (hu : U ⊆ S) (hd : Disjoint U C) :
      (∑ i ∈ U, v i) = F (∑ i ∈ U, a i) := by
    let t := ∑ i ∈ U, a i
    obtain ⟨V, hV, z, hz, he'⟩ := target_cover a C
      (fun i hi => ha i (hC hi)) T hc ⟨0, ht0⟩ t
    have h1 : (∑ i ∈ U ∪ V, a i) = z := by
      rw [sum_union (hd.mono_right hV)]
      exact (sub_eq_iff_eq_add.mp he').symm
    have h2 : (∑ i ∈ R t ∪ V, a i) = z := by
      rw [sum_union (hBC.mono (hr t) hV), he]
      exact (sub_eq_iff_eq_add.mp he').symm
    have hh := hv _ (union_subset hu (hV.trans hC))
      _ (union_subset ((hr t).trans hBS) (hV.trans hC)) (h1.symm ▸ hz) (h1.trans h2.symm)
    rw [sum_union (hd.mono_right hV), sum_union (hBC.mono (hr t) hV)] at hh
    exact add_right_cancel hh
  have hz : F 0 = 0 := by simpa using (agree ∅ (empty_subset _) (by simp)).symm
  have step (t : ZMod p) : F (t+a j) = F t + v j := by
    have hjB : j ∉ R t := fun h => notMem_erase _ _ (hB (hr t h))
    have hjC : j ∉ C := fun h => notMem_erase _ _ (mem_sdiff.mp h).1
    have h := agree (insert j (R t)) (insert_subset hj ((hr t).trans hBS))
      (disjoint_insert_left.mpr ⟨hjC, hBC.mono_left (hr t)⟩)
    rw [sum_insert hjB, sum_insert hjB, he, add_comm (a j), add_comm (v j)] at h
    exact h.symm
  have hadd (x y : ZMod p) : F (x+y) = F x + F y := by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, n • a j = y :=
      ⟨(y / a j).val, by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ (ha j hj)]⟩
    induction n with
    | zero => simp [hz]
    | succ n ih => rw [succ_nsmul, ← add_assoc, step, ih, step, add_assoc]
  let χ := AddMonoidHom.mk' F hadd
  refine ⟨χ, fun i hi => ?_⟩
  by_cases hic : i ∈ C
  · have hni : i ∉ R (-a i) := fun h => disjoint_left.mp hBC (hr _ h) hic
    have hsub := insert_subset hi ((hr (-a i)).trans hBS)
    have hsum : (∑ j ∈ insert i (R (-a i)), a j) = 0 := by
      rw [sum_insert hni, he, add_neg_cancel]
    have hv' := hv _ hsub ∅ (empty_subset _) (hsum.symm ▸ ht0) (by rw [hsum, sum_empty])
    rw [sum_insert hni, sum_empty] at hv'
    change v i + χ (-a i) = 0 at hv'
    rwa [map_neg, ← sub_eq_add_neg, sub_eq_zero] at hv'
  · change v i = F (a i)
    simpa using agree {i} (singleton_subset_iff.mpr hi) (disjoint_singleton_left.mpr hic)

/-- With at least 2p−1 positions the zero fiber alone suffices. -/
theorem line_hom (S : Finset ι) (a : ι → ZMod p) (v : ι → H)
    (ha : ∀ i ∈ S, a i ≠ 0) (hs : 2*p-1 ≤ S.card)
    (hz : ∀ I ⊆ S, ∑ i ∈ I, a i = 0 → ∑ i ∈ I, v i = 0) :
    ∃ χ : ZMod p →+ H, ∀ i ∈ S, v i = χ (a i) := by
  have hp := (Fact.out : p.Prime).two_le
  apply fiber_hom S {0} a v ha (by omega) (by rw [card_singleton]; omega) (by simp)
  intro I hi J hj h he
  rw [mem_singleton] at h
  exact (hz I hi h).trans (hz J hj (he.symm.trans h)).symm

end RankThree
