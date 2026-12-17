module

public import RankThree.ReserveCover
import Mathlib.Tactic.FinCases

/-! A subspace with few exceptional positions and three disjoint reserves.
Minimizing a dimension penalty implements the descending-subspace argument. -/

@[expose] public section
namespace RankThree
open Finset Module

variable {p : ℕ} [Fact p.Prime] {G ι : Type} [AddCommGroup G] [Module (ZMod p) G]

/-- Data of the three reserves from the first section of the paper. -/
structure Reserves (a : ι → G) (U : Finset ι) (W : Submodule (ZMod p) G)
    (S : Finset ι) (R : Fin 3 → Finset ι) : Prop where
  subset : S ⊆ U
  inside : ∀ i ∈ U, i ∈ S ↔ a i ∈ W
  exceptions : U.card ≤ S.card + 90*p
  many : ∀ V : Submodule (ZMod p) G, V < W →
    ∃ T ⊆ S, 30*p ≤ T.card ∧ ∀ i ∈ T, a i ∉ V
  disjoint : Pairwise (fun i j => Disjoint (R i) (R j))
  contained : ∀ j, R j ⊆ S
  size : ∀ j, (R j).card ≤ 9*p
  cover : ∀ j, ∀ w ∈ W, ∃ T ⊆ R j, ∑ i ∈ T, a i = w

variable [Fintype G]

private theorem robust_space (hd : finrank (ZMod p) G ≤ 3) (a : ι → G) (U : Finset ι) :
    ∃ (W : Submodule (ZMod p) G) (S : Finset ι), S ⊆ U ∧
      (∀ i ∈ U, i ∈ S ↔ a i ∈ W) ∧ U.card ≤ S.card + 90*p ∧
      ∀ V : Submodule (ZMod p) G, V < W →
        ∃ T ⊆ S, 30*p ≤ T.card ∧ ∀ i ∈ T, a i ∉ V := by
  classical
  let inside (V : Submodule (ZMod p) G) := U.filter fun i => a i ∈ V
  let loss (V : Submodule (ZMod p) G) := U.card - (inside V).card + finrank (ZMod p) V * (30*p)
  have hex : ∃ n, ∃ V, loss V = n := ⟨_, ⊤, rfl⟩
  obtain ⟨W, hW⟩ := Nat.find_spec hex
  have hmin (V) : loss W ≤ loss V := hW.trans_le (Nat.find_min' hex ⟨V, rfl⟩)
  refine ⟨W, inside W, filter_subset _ _, ?_, ?_, ?_⟩
  · intro i hi
    simp [inside, hi]
  · have htop : inside ⊤ = U := by simp [inside]
    have h := hmin ⊤
    unfold loss at h
    rw [htop, Nat.sub_self, zero_add] at h
    have := Nat.mul_le_mul_right (30*p) ((Submodule.finrank_le (⊤ : Submodule (ZMod p) G)).trans hd)
    omega
  · intro V hV
    have hs : inside V ⊆ inside W := fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1, hV.le (mem_filter.mp hi).2⟩
    refine ⟨inside W \ inside V, sdiff_subset, ?_, ?_⟩
    · have h := hmin V
      unfold loss at h
      have hdim := Nat.mul_le_mul_right (30*p) (Submodule.finrank_lt_finrank_of_lt hV)
      rw [Nat.succ_mul] at hdim
      have := card_sdiff_add_card_eq_card hs
      have hW' : (inside W).card ≤ U.card := card_le_card (filter_subset _ _)
      omega
    · intro i hi hv
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hi).1).1, hv⟩)

variable [DecidableEq ι]

/-- Select at most 90p exceptions and three disjoint covers of size at most 9p each. -/
theorem exists_reserves (hd : finrank (ZMod p) G ≤ 3) (a : ι → G) (U : Finset ι) :
    ∃ W : Submodule (ZMod p) G, ∃ S R, Reserves a U W S R := by
  obtain ⟨W, S, hs, hi, he, hm⟩ := robust_space hd a U
  have hS : Reserve.Supply a S W (30*p) := by
    intro T ht
    have hle : Submodule.span (ZMod p) (a '' ↑(S \ T)) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, h, rfl⟩
      have his := (mem_sdiff.mp h).1
      exact (hi i (hs his)).mp his
    by_contra hne
    obtain ⟨X, hX, hc, hout⟩ := hm _ (lt_of_le_of_ne hle hne)
    apply ht.not_ge
    refine hc.trans (card_le_card ?_)
    intro i hix
    by_contra hit
    exact hout i hix (Submodule.subset_span ⟨i, mem_sdiff.mpr ⟨hX hix, hit⟩, rfl⟩)
  obtain ⟨A, ha, hca, hfa⟩ := Reserve.cover hd a W S (fun T h => hS T (by omega))
  obtain ⟨B, hb, hcb, hfb⟩ := Reserve.cover hd a W _ (hS.remove A (by omega))
  obtain ⟨C, hc, hcc, hfc⟩ := Reserve.cover hd a W _ (hS.remove (A ∪ B)
    (by have := card_union_le A B; omega))
  have hab : Disjoint A B := ((subset_sdiff.mp hb).2).symm
  have hac : Disjoint A C := (subset_sdiff.mp hc).2.symm.mono_left subset_union_left
  have hbc : Disjoint B C := (subset_sdiff.mp hc).2.symm.mono_left subset_union_right
  refine ⟨W, S, ![A, B, C], hs, hi, he, hm, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | contradiction | exact hab | exact hab.symm | exact hac | exact hac.symm |
        exact hbc | exact hbc.symm
  · intro i
    fin_cases i
    · exact ha
    · exact hb.trans sdiff_subset
    · exact hc.trans sdiff_subset
  · intro i
    fin_cases i
    · exact hca
    · exact hcb
    · exact hcc
  · intro i
    fin_cases i
    · exact hfa
    · exact hfb
    · exact hfc

end RankThree
