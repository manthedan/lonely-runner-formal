module

public import RankThree.CommonCompletion
public import RankThree.InsideLabels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-! For a long balanced sequence, the whole plane has the three required
reserves. The integer labels on the inside therefore suffice on their own. -/

public section
namespace RankThree.Balanced
open Finset Module
open scoped Classical

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G]
  {p e : ℕ} [Fact p.Prime] [Module (ZMod p) G] {S : Finset ι} {y : ι → G} {M : ℤ}

private theorem large_reserves (h : Balanced p S y) (hs : 90*p < S.card) :
    ∃ R, Reserves y S (⊤ : Submodule (ZMod p) G) S R := by
  have hd := h.dim.trans_le (by decide : 2 ≤ 3)
  have hm (V : Submodule (ZMod p) G) (hv : V < ⊤) :
      ∃ T ⊆ S, 30*p ≤ T.card ∧ ∀ i ∈ T, y i ∉ V := by
    obtain ⟨l, hl, he⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hv inferInstance
    have hlc := (h.line _ (plane_kernel h.dim l hl)).1
    have hcount := card_filter_add_card_filter_not (s := S) (fun i => y i ∈ l.ker)
    refine ⟨S.filter (fun i => y i ∉ l.ker), filter_subset _ _, by omega, ?_⟩
    intro i hi hy
    apply (mem_filter.mp hi).2
    rw [LinearMap.mem_ker, ← Submodule.mem_bot (R := ZMod p), ← he]
    exact Submodule.mem_map.mpr ⟨_, hy, rfl⟩
  have hS : Reserve.Supply y S (⊤ : Submodule (ZMod p) G) (30*p) := by
    intro T ht
    by_contra hne
    obtain ⟨X, hX, hc, hout⟩ := hm _ (lt_top_iff_ne_top.mpr hne)
    apply ht.not_ge
    refine hc.trans (card_le_card ?_)
    intro i hix
    by_contra hit
    exact hout i hix (Submodule.subset_span ⟨i, mem_sdiff.mpr ⟨hX hix, hit⟩, rfl⟩)
  obtain ⟨A, ha, hca, hfa⟩ := Reserve.cover hd y ⊤ S (fun T h => hS T (by omega))
  obtain ⟨B, hb, hcb, hfb⟩ := Reserve.cover hd y ⊤ _ (hS.remove A (by omega))
  obtain ⟨C, hc, hcc, hfc⟩ := Reserve.cover hd y ⊤ _ (hS.remove (A ∪ B)
    (by have := card_union_le A B; omega))
  have hab : Disjoint A B := ((subset_sdiff.mp hb).2).symm
  have hac : Disjoint A C := (subset_sdiff.mp hc).2.symm.mono_left subset_union_left
  have hbc : Disjoint B C := (subset_sdiff.mp hc).2.symm.mono_left subset_union_right
  refine ⟨![A, B, C], Subset.refl _, fun i hi => by simp [hi], by omega, hm, ?_, ?_, ?_, ?_⟩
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

/-- An integer lift on every zero set, with no upper bound on sequence length. -/
theorem large_lift (h : Balanced p S y) (hs : 90*p < S.card) (hpe : p ∣ e)
    (hm : 0 ≤ M) (he : 56*M < e) (c : ι → ZMod e) (f : Finset ι → ℤ)
    (hf : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → |f I| ≤ M ∧ (f I : ZMod e) = ∑ i ∈ I, c i) :
    ∃ x : ι → ℤ, ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → f I = ∑ i ∈ I, x i := by
  obtain ⟨R, hr⟩ := h.large_reserves hs
  obtain ⟨χ, x, ex, hx⟩ := inside_aux (L := S.card) hr c hpe he hm (by omega) (by omega)
    (fun I hi _ hy => ⟨f I, hf I hi hy⟩)
  refine ⟨x, ?_⟩
  intro I hi hy
  obtain ⟨hb, ef⟩ := hf I hi hy
  apply small_unique (e := e) (M := 14*M) (by omega) (by omega) (hx I hi (card_le_card hi))
  rw [ef, Int.cast_sum, sum_congr rfl (fun i h => ex i (hi h)), sum_sub_distrib, ← map_sum,
    hy, map_zero, sub_zero]

end RankThree.Balanced
