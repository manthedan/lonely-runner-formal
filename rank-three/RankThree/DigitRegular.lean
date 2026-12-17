module

public import RankThree.DigitTop
public import RankThree.DigitSelection
public import RankThree.Wronskian
public import RankThree.TopGeometry

/-! A lift modulo p² is impossible if at most p−1 positions are vertical.
The digit test applies to all deletions from any selection of 3p−1 positions.
The Wronskian then forces two heavy slopes in every selection. -/

public section
namespace RankThree
open Finset Module Polynomial
open scoped Classical

variable {ι G : Type} [DecidableEq ι] [Fintype G] [AddCommGroup G]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

theorem digit_second_form (hd : finrank (ZMod p) G = 2)
    (a : G →ₗ[ZMod p] ZMod p) (ha : a ≠ 0) :
    ∃ b : G →ₗ[ZMod p] ZMod p, (∀ t : ZMod p, b + t • a ≠ 0) ∧
      (∀ x, a x = 0 → b x = 0 → x = 0) := by
  have hk := plane_kernel hd a ha
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := a.ker)
    (fun h => by rw [h, finrank_bot] at hk; omega)
  obtain ⟨b, hb, _⟩ := Submodule.exists_le_ker_of_notMem
    (show x ∉ (⊥ : Submodule (ZMod p) G) from hx')
  refine ⟨b, ?_, ?_⟩
  · intro t h
    have := LinearMap.congr_fun h x
    simp [LinearMap.mem_ker.mp hx, hb] at this
  · intro z hz hz'
    have hlt : a.ker ⊓ b.ker < a.ker :=
      lt_of_le_not_ge inf_le_left fun h => hb (LinearMap.mem_ker.mp (Submodule.mem_inf.mp (h hx)).2)
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    have he : a.ker ⊓ b.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hm : z ∈ a.ker ⊓ b.ker :=
      Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr hz, LinearMap.mem_ker.mpr hz'⟩
    rwa [he, Submodule.mem_bot] at hm

theorem no_digit_regular (hd : Module.finrank (ZMod p) G = 2) (S : Finset ι) (y : ι → G)
    (hy : ∀ i ∈ S, y i ≠ 0) (hs : 3*p-1 ≤ S.card)
    (hline : ∀ V : Submodule (ZMod p) G, Module.finrank (ZMod p) V = 1 →
      (S.filter fun i => y i ∈ V).card ≤ 2*p-2 ∧ 2*p-1 ≤ (S.filter fun i => y i ∉ V).card)
    (a : G →ₗ[ZMod p] ZMod p) (x : ι → ℤ) (hx : ∀ i ∈ S, (x i : ZMod p) = a (y i))
    (hz : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → (p:ℤ)^2 ∣ ∑ i ∈ I, x i)
    (hvert : (S.filter fun i => a (y i) = 0).card ≤ p-1) :
    ∀ i ∈ S, (x i : ZMod p) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  by_cases ha : a = 0
  · intro i hi
    rw [hx i hi, ha, LinearMap.zero_apply]
  obtain ⟨b, hb, hab⟩ := digit_second_form hd a ha
  let u := fun i => a (y i)
  let v := fun i => b (y i)
  let c := fun i => -v i / u i
  let P := fun t i => u i ≠ 0 ∧ c i = t
  have hmem (t : ZMod p) (i : ι) (h : P t i) : y i ∈ (b + t • a).ker :=
    slope_mem a b _ h.1 _ h.2
  have hout (t) : 2*p-1 ≤ (S.filter fun i => ¬P t i).card := by
    apply (hline _ (plane_kernel hd _ (hb t))).2.trans
    apply card_le_card
    intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, fun h => hn (hmem t i h)⟩
  exfalso
  apply no_two_heavy (by omega : 0 < p) S hs P
    (fun _ _ _ h₁ h₂ => h₁.2.symm.trans h₂.2) hout
  intro T hT ht
  let U := T.filter fun i => u i ≠ 0
  have hsize : 2*p ≤ U.card := by
    have hcount := card_filter_add_card_filter_not (s := T) (fun i => u i = 0)
    have hsmall := (card_le_card (filter_subset_filter (fun i => u i = 0) hT)).trans hvert
    change 2*p ≤ (T.filter fun i => ¬ u i = 0).card
    omega
  have hmax (t) : (U.filter fun i => c i = t).card ≤ 2*p-2 := by
    apply le_trans _ (hline _ (plane_kernel hd _ (hb t))).1
    apply card_le_card
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hT hi, hmem t i ⟨hn, he⟩⟩
  have htop (i) (hi : i ∈ U) :
      (∏ j ∈ U.erase i, (X - C (c j))).coeff (2*p-1) = 0 := by
    have hsub : T.erase i ⊆ S := (erase_subset i T).trans hT
    have h₁ : ∀ j ∈ T.erase i, u j = 0 → v j ≠ 0 :=
      fun j hj hu hv => hy j (hsub hj) (hab _ hu hv)
    have h₂ : (T.erase i).card = 3*p-2 := by
      rw [card_erase_of_mem (mem_filter.mp hi).1]
      omega
    have h₃ := digit_top (T.erase i) u v x h₂ (fun j hj => hx j (hsub hj)) (by
      intro I hi' h₁' h₂'
      exact hz I (hi'.trans hsub) (hab _ (by rw [map_sum]; exact h₁') (by rw [map_sum]; exact h₂')))
    simpa only [U, filter_erase, c] using slope_vanishing _ u v h₁ _ h₃
  have hlt := card_filter_le T (fun i => u i ≠ 0)
  have hh := wronskian_two U c hsize (by unfold U; omega) htop hmax
  simpa only [U, filter_filter, P] using hh

end RankThree
