module

public import RankThree.DensePair
public import RankThree.CyclicCover
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! In a line or plane, four disjoint short blocks each realize all
elements of a translate of one common dense set. -/

public section
namespace RankThree
open Finset Module
open scoped Classical

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

private theorem line_reserve (hd : finrank (ZMod p) G = 1)
    (S : Finset ι) (y : ι → G) (hy : ∀ i ∈ S, y i ≠ 0) (hs : p ≤ S.card)
    (X : Finset ι) (hx : X.card ≤ p/2) :
    ∃ T ⊆ S \ X, T.card ≤ p/16 ∧ Fintype.card G ≤ 10^15 * (Dense.sums y T).card := by
  let e := LinearEquiv.ofFinrankEq G (ZMod p) (hd.trans (finrank_self (ZMod p)).symm)
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (s := S \ X) (n := p/16)
    (by have := card_le_card_sdiff_add_card (s := S) (t := X); omega)
  refine ⟨T,hT,ht.le,?_⟩
  have h := cyclic_count (fun i => e (y i)) T
    (fun i hi => (map_ne_zero_iff e e.injective).mpr (hy i (mem_sdiff.mp (hT hi)).1))
  have hsum : (Dense.sums y T).image e = T.powerset.image (fun I => ∑ i ∈ I, e (y i)) := by
    simp only [Dense.sums, image_image, Function.comp_def, map_sum]
  rw [← hsum, card_image_of_injective _ e.injective] at h
  rw [Fintype.card_congr e.toEquiv, ZMod.card]
  omega

omit [Fact p.Prime] [Module (ZMod p) G] in
private theorem four_blocks (S : Finset ι) (y : ι → G)
    (h : ∀ X : Finset ι, X.card ≤ p/2 →
      ∃ T ⊆ S \ X, T.card ≤ p/16 ∧ Fintype.card G ≤ 10^15 * (Dense.sums y T).card) :
    ∃ R : Fin 4 → Finset ι, (∀ j, R j ⊆ S) ∧ (∀ j, 16*(R j).card ≤ p) ∧
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
      ∀ j, Fintype.card G ≤ 10^15 * (Dense.sums y (R j)).card := by
  obtain ⟨A,hA,ha,h₁⟩ := h ∅ (by simp)
  obtain ⟨B,hB,hb,h₂⟩ := h A (by omega)
  have hab := card_union_le A B
  obtain ⟨C,hC,hc,h₃⟩ := h (A ∪ B) (by omega)
  obtain ⟨D,hD,hd,h₄⟩ := h (A ∪ B ∪ C) (by have := card_union_le (A ∪ B) C; omega)
  obtain ⟨hA,-⟩ := subset_sdiff.mp hA
  obtain ⟨hB,hba⟩ := subset_sdiff.mp hB
  obtain ⟨hC,hc'⟩ := subset_sdiff.mp hC
  obtain ⟨hD,hd'⟩ := subset_sdiff.mp hD
  obtain ⟨hca,hcb⟩ := disjoint_union_right.mp hc'
  obtain ⟨hd',hdc⟩ := disjoint_union_right.mp hd'
  obtain ⟨hda,hdb⟩ := disjoint_union_right.mp hd'
  refine ⟨![A,B,C,D], ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> assumption
  · have hA' : 16*A.card ≤ p := by omega
    have hB' : 16*B.card ≤ p := by omega
    have hC' : 16*C.card ≤ p := by omega
    have hD' : 16*D.card ≤ p := by omega
    intro j
    fin_cases j <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption | symm; assumption
  · intro j
    fin_cases j <;> assumption

private theorem four_shifts (A : Fin 4 → Finset G)
    (h : ∀ j, Fintype.card G ≤ 10^15 * (A j).card) :
    ∃ E : Finset G, ∃ t : Fin 4 → G, Fintype.card G ≤ 10^60 * E.card ∧
      ∀ j, ∀ a ∈ E, a + t j ∈ A j := by
  obtain ⟨u,hu⟩ := Dense.common_shift _ _ (h 0) (h 1)
  obtain ⟨v,hv⟩ := Dense.common_shift _ _ (h 2) (h 3)
  let B := (A 0).filter fun a => a + u ∈ A 1
  let C := (A 2).filter fun a => a + v ∈ A 3
  obtain ⟨w,hw⟩ := Dense.common_shift B C hu hv
  refine ⟨B.filter fun a => a + w ∈ C, ![0,u,w,w+v], hw, ?_⟩
  intro j a ha
  obtain ⟨hab,hac⟩ := mem_filter.mp ha
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hab
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hac
  fin_cases j
  · exact (add_zero a).symm ▸ h₁
  · exact h₂
  · exact h₃
  · exact add_assoc a w v ▸ h₄

theorem four_reserves (hd : finrank (ZMod p) G = 1 ∨ finrank (ZMod p) G = 2)
    (S : Finset ι) (y : ι → G) (hy : ∀ i ∈ S, y i ≠ 0) (hs : p ≤ S.card)
    (hout : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      finrank (ZMod p) G = 2 → p ≤ (S.filter fun i => y i ∉ V).card) :
    ∃ R : Fin 4 → Finset ι, ∃ E : Finset G, ∃ t : Fin 4 → G,
      (∀ j, R j ⊆ S) ∧ (∀ j, 16*(R j).card ≤ p) ∧
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧ Fintype.card G ≤ 10^60 * E.card ∧
      ∀ j, ∀ a ∈ E, ∃ I ⊆ R j, ∑ i ∈ I, y i = a + t j := by
  obtain ⟨R,hR,hr,hdis,hsize⟩ := four_blocks (p := p) S y (by
    rcases hd with hd | hd
    · exact line_reserve hd S y hy hs
    · exact Dense.reserve hd S y (fun V hv => hout V hv hd))
  obtain ⟨E,t,hE,ht⟩ := four_shifts (fun j => Dense.sums y (R j)) hsize
  exact ⟨R,E,t,hR,hr,hdis,hE,fun j a ha => (Dense.mem_sums _ _ _).mp (ht j a ha)⟩

end RankThree
