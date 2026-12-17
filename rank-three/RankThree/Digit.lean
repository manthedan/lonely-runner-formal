module

public import RankThree.DigitRegular
public import RankThree.DigitDescent

/-! The two-digit obstruction in a plane. If many positions are vertical,
select p−1 of them and 2p−1 nonvertical positions. The test coefficient
after normalization is then the leading coefficient of a monic polynomial,
so it cannot vanish. -/

public section
namespace RankThree
open Finset Module Polynomial
open scoped Classical

variable {ι G : Type} [DecidableEq ι] [Fintype G] [AddCommGroup G]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

theorem no_digit (hd : Module.finrank (ZMod p) G = 2) (S : Finset ι) (y : ι → G)
    (hy : ∀ i ∈ S, y i ≠ 0) (hs : 3*p-1 ≤ S.card)
    (hline : ∀ V : Submodule (ZMod p) G, Module.finrank (ZMod p) V = 1 →
      (S.filter fun i => y i ∈ V).card ≤ 2*p-2 ∧ 2*p-1 ≤ (S.filter fun i => y i ∉ V).card)
    (a : G →ₗ[ZMod p] ZMod p) (x : ι → ℤ) (hx : ∀ i ∈ S, (x i : ZMod p) = a (y i))
    (hz : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → (p:ℤ)^2 ∣ ∑ i ∈ I, x i) :
    ∀ i ∈ S, (x i : ZMod p) = 0 := by
  by_cases ha : a = 0
  · intro i hi
    rw [hx i hi, ha, LinearMap.zero_apply]
  by_cases hv : (S.filter fun i => a (y i) = 0).card ≤ p-1
  · exact no_digit_regular hd S y hy hs hline a x hx hz hv
  obtain ⟨b, -, hab⟩ := digit_second_form hd a ha
  let u := fun i => a (y i)
  let v := fun i => b (y i)
  have ho : 2*p-1 ≤ (S.filter fun i => u i ≠ 0).card := by
    simpa only [LinearMap.mem_ker, u] using (hline _ (plane_kernel hd a ha)).2
  obtain ⟨U, hu, hU⟩ := exists_subset_card_eq ho
  obtain ⟨V, hv', hV⟩ := exists_subset_card_eq
    (show p-1 ≤ (S.filter fun i => u i = 0).card from (le_of_not_ge hv))
  have hdis : Disjoint U V := disjoint_left.mpr fun i hi hj =>
    (mem_filter.mp (hu hi)).2 (mem_filter.mp (hv' hj)).2
  have hin : U ∪ V ⊆ S := union_subset (hu.trans (filter_subset _ _))
    (hv'.trans (filter_subset _ _))
  have hp := (Fact.out : p.Prime).two_le
  have he : (U ∪ V).card = 3*p-2 := by rw [card_union_of_disjoint hdis, hU, hV]; omega
  have htop := digit_top (U ∪ V) u v x he (fun i hi => hx i (hin hi)) (by
    intro I hi h₁ h₂
    exact hz I (hi.trans hin) (hab _ (by rw [map_sum]; exact h₁) (by rw [map_sum]; exact h₂)))
  have hc := slope_vanishing _ u v (fun i hi h₁ h₂ => hy i (hin hi) (hab _ h₁ h₂)) _ htop
  have hfilter : (U ∪ V).filter (fun i => u i ≠ 0) = U := by
    have h₁ : U.filter (fun i => u i ≠ 0) = U :=
      filter_eq_self.mpr fun _ hi => (mem_filter.mp (hu hi)).2
    have h₂ : V.filter (fun i => u i ≠ 0) = ∅ :=
      filter_eq_empty_iff.mpr fun _ hi hh => hh (mem_filter.mp (hv' hi)).2
    rw [filter_union, h₁, h₂, union_empty]
  rw [hfilter] at hc
  let F := ∏ i ∈ U, (X - C (-v i / u i))
  have hmono : F.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hdeg : F.natDegree = 2*p-1 := by
    unfold F
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp [hU]
  change F.coeff (2*p-1) = 0 at hc
  rw [← hdeg, coeff_natDegree, hmono.leadingCoeff] at hc
  exact (one_ne_zero hc).elim

end RankThree
