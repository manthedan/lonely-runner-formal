module

public import RankThree.TopGeometry
public import RankThree.TopSlope
public import RankThree.Wronskian

/-! Coverage in the plane. If there is no long line, a missed value would
force the degree p−1 coefficient to vanish after every deletion. The
Wronskian then forces a long line. -/

public section
namespace RankThree
open Finset Module Polynomial
open scoped Classical

variable {ι G : Type} [DecidableEq ι] [Fintype G] [AddCommGroup G]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

theorem plane_cover (hd : finrank (ZMod p) G = 2) (S : Finset ι) (y : ι → G)
    (hy : ∀ i ∈ S, y i ≠ 0) (hs : 2*p-1 ≤ S.card)
    (hout : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      p-1 ≤ (S.filter fun i => y i ∉ V).card) :
    ∀ g : G, ∃ U ⊆ S, ∑ i ∈ U, y i = g := by
  intro g
  by_cases hl : ∃ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 ∧
      p-1 ≤ (S.filter fun i => y i ∈ V).card
  · obtain ⟨V, hv, hV⟩ := hl
    exact plane_cover_of_line hd S y hy V hv hV (hout V hv) g
  push Not at hl
  obtain ⟨T, ht, hc⟩ := exists_subset_card_eq hs
  obtain ⟨a, b, ha, hb, hinj⟩ := plane_forms hd
  let R := T.filter (fun i => a (y i) ≠ 0)
  let c := fun i => -b (y i) / a (y i)
  have hr : p ≤ R.card := by
    have hle := card_le_card (filter_subset_filter (fun i => y i ∈ a.ker) ht)
    have hlt := hl a.ker (plane_kernel hd a ha)
    have hsum := card_filter_add_card_filter_not (s := T) (fun i => a (y i) = 0)
    simp only [LinearMap.mem_ker] at hle hlt
    change (T.filter fun i => a (y i) = 0).card + R.card = T.card at hsum
    omega
  have hr' : R.card < 2*p := by
    have hle : R.card ≤ T.card := card_le_card (filter_subset _ _)
    have := (Fact.out : p.Prime).pos
    omega
  by_contra hmiss
  have hcoeff (i : ι) (hi : i ∈ R) :
      (∏ j ∈ R.erase i, (X - C (c j))).coeff (p-1) = 0 := by
    have hit : i ∈ T := (mem_filter.mp hi).1
    have hsub := (erase_subset i T).trans ht
    have hlen : (T.erase i).card = 2*p-2 := by rw [card_erase_of_mem hit, hc]; omega
    unfold R c
    rw [← filter_erase]
    refine slope_vanishing (T.erase i) (fun j => a (y j)) (fun j => b (y j)) ?_ _
      (top_missed _ _ _ (a g) (b g) hlen ?_)
    · intro j hj h1 h2
      exact hy j (hsub hj) (hinj _ _ (h1.trans (map_zero _).symm) (h2.trans (map_zero _).symm))
    · intro U hu h1 h2
      apply hmiss
      refine ⟨U, hu.trans hsub, hinj _ _ ?_ ?_⟩
      · rwa [map_sum]
      · rwa [map_sum]
  obtain ⟨t, he⟩ := wronskian_one R c hr hr' hcoeff
  have hv := plane_kernel hd _ (hb t)
  have hsub : R.filter (fun i => c i = t) ⊆ S.filter (fun i => y i ∈ (b + t • a).ker) := by
    intro i hi
    obtain ⟨hi, heq⟩ := mem_filter.mp hi
    obtain ⟨hi, hne⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ht hi, slope_mem a b (y i) hne t heq⟩
  have hlt := hl _ hv
  have hle := card_le_card hsub
  omega

end RankThree
