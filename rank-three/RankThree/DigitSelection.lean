module

public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic

/-! The last selection argument in the two-digit obstruction.
Colors represent nonvertical slopes. A position may be uncolored. -/

public section
namespace RankThree
open Finset

theorem no_two_heavy {ι α : Type} [DecidableEq ι] {p : ℕ} (hp : 0 < p)
    (S : Finset ι) (hs : 3*p-1 ≤ S.card)
    (P : α → ι → Prop) [∀ a, DecidablePred (P a)]
    (huniq : ∀ i x y, P x i → P y i → x = y)
    (hout : ∀ x, 2*p-1 ≤ (S.filter fun i => ¬P x i).card)
    (hall : ∀ T ⊆ S, T.card = 3*p-1 → ∃ x y, x ≠ y ∧
      p+1 ≤ (T.filter (P x)).card ∧ p+1 ≤ (T.filter (P y)).card) : False := by
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hs
  obtain ⟨x, _, _, hx, _⟩ := hall T hT ht
  obtain ⟨A, ha, hA⟩ := exists_subset_card_eq (show p ≤ (T.filter (P x)).card by omega)
  obtain ⟨B, hb, hB⟩ := exists_subset_card_eq (hout x)
  obtain ⟨R, hbr, hr, hR⟩ := exists_subsuperset_card_eq
    (hb.trans (filter_subset _ _)) (by omega : B.card ≤ 3*p-1) hs
  have hxR : (R.filter (P x)).card ≤ p := by
    have hbn : B ⊆ R.filter fun i => ¬ P x i := fun i hi =>
      mem_filter.mpr ⟨hbr hi, (mem_filter.mp (hb hi)).2⟩
    have := card_filter_add_card_filter_not (s := R) (P x)
    have := card_le_card hbn
    omega
  obtain ⟨y, z, hyz, hy, hz⟩ := hall R hr hR
  have hxy : x ≠ y := by rintro rfl; omega
  have hxz : x ≠ z := by rintro rfl; omega
  obtain ⟨C, hc, hC⟩ := exists_subset_card_eq (show p ≤ (R.filter (P y)).card by omega)
  obtain ⟨D, hd, hD⟩ := exists_subset_card_eq (show p-1 ≤ (R.filter (P z)).card by omega)
  have hdis {L M U V : Finset ι} {a b : α} (hne : a ≠ b)
      (hu : U ⊆ L.filter (P a)) (hv : V ⊆ M.filter (P b)) : Disjoint U V :=
    disjoint_left.mpr fun i hi hj => hne (huniq i _ _ (mem_filter.mp (hu hi)).2
      (mem_filter.mp (hv hj)).2)
  have hin : A ∪ C ∪ D ⊆ S := union_subset
    (union_subset (ha.trans ((filter_subset _ _).trans hT))
      (hc.trans ((filter_subset _ _).trans hr))) (hd.trans ((filter_subset _ _).trans hr))
  have hcard : (A ∪ C ∪ D).card = 3*p-1 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdis hxz ha hd, hdis hyz hc hd⟩),
      card_union_of_disjoint (hdis hxy ha hc), hA, hC, hD]
    omega
  obtain ⟨w, _, _, hw, _⟩ := hall _ hin hcard
  have he {L U : Finset ι} {a : α} (hne : a ≠ w) (hu : U ⊆ L.filter (P a)) :
      U.filter (P w) = ∅ :=
    filter_eq_empty_iff.mpr fun i hi h' => hne (huniq i _ _ (mem_filter.mp (hu hi)).2 h')
  rw [filter_union, filter_union] at hw
  by_cases hxw : x = w
  · subst w
    rw [he (Ne.symm hxy) hc, he (Ne.symm hxz) hd, union_empty, union_empty] at hw
    have := card_filter_le A (P x)
    omega
  rw [he hxw ha, empty_union] at hw
  by_cases hyw : y = w
  · subst w
    rw [he (Ne.symm hyz) hd, union_empty] at hw
    have := card_filter_le C (P y)
    omega
  rw [he hyw hc, empty_union] at hw
  have := card_filter_le D (P w)
  omega

end RankThree
