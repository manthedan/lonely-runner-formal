module

public import RankThree.DigitVertical
public import RankThree.Wronskian

/-! Nonzero signed counts on a critical block in a plane. -/

public section
namespace RankThree
open Finset Module Polynomial
open scoped Classical
variable {ι G : Type} [DecidableEq ι] [Fintype G] [AddCommGroup G]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

omit [DecidableEq ι] [Fintype G] in
theorem signedCount_plane (Q : Finset ι) (y : ι → G) (a b : G →ₗ[ZMod p] ZMod p)
    (hab : ∀ x, a x = 0 → b x = 0 → x = 0) (hc : Q.card = 2*p-2) :
    signedCount p y Q = (-1 : ZMod p)^Q.card *
      (∏ i ∈ Q, (C (a (y i)) * X + C (b (y i)))).coeff (p-1) := by
  have hp := (Fact.out : p.Prime).two_le
  have he := top_choose (p := p) (fun i => (a (y i)).val) (fun i => (b (y i)).val)
    Q (p-1) (p-1) (p-1) (p-1) (by omega)
  simp only [choose_indicator (p := p) 1 (pow_one p).symm, Nat.cast_sum, ZMod.natCast_zmod_val,
    ← map_sum] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro I hi
  by_cases hy : ∑ i ∈ I, y i = 0
  · simp [hy]
  by_cases ha : a (∑ i ∈ I, y i) = 0
  · have hb : b (∑ i ∈ I, y i) ≠ 0 := fun h => hy (hab _ ha h)
    simp only [ite_eq_right hy, ite_eq_right hb, mul_zero]
  simp only [ite_eq_right hy, ite_eq_right ha, mul_zero, zero_mul]

theorem signedCount_split (S : Finset ι) (y : ι → G) (hy : ∀ i ∈ S, y i ≠ 0)
    (hd : finrank (ZMod p) G = 2) (V : Submodule (ZMod p) G) (hv : finrank (ZMod p) V = 1)
    (hin : p-1 ≤ (S.filter fun i => y i ∈ V).card)
    (hout : p-1 ≤ (S.filter fun i => y i ∉ V).card) :
    ∃ Q ⊆ S, Q.card = 2*p-2 ∧ signedCount p y Q ≠ 0 := by
  have ht : V < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    rintro rfl
    rw [finrank_top, hd] at hv
    contradiction
  obtain ⟨a, ha, hker⟩ := V.exists_le_ker_of_lt_top ht
  have he : V = a.ker := Submodule.eq_of_le_of_finrank_le hker (by rw [hv, plane_kernel hd a ha])
  obtain ⟨b, hab⟩ := plane_companion hd a ha
  obtain ⟨B, hB, hb⟩ := exists_subset_card_eq hin
  obtain ⟨D, hD, hd'⟩ := exists_subset_card_eq hout
  have hdis : Disjoint B D := disjoint_left.mpr fun i hi hj =>
    (mem_filter.mp (hD hj)).2 (mem_filter.mp (hB hi)).2
  have hc : (B ∪ D).card = 2*p-2 := by rw [card_union_of_disjoint hdis, hb, hd']; omega
  refine ⟨B ∪ D, union_subset (hB.trans (filter_subset _ _)) (hD.trans (filter_subset _ _)), hc, ?_⟩
  have haB (i : ι) (hi : i ∈ B) : a (y i) = 0 :=
    LinearMap.mem_ker.mp (hker (mem_filter.mp (hB hi)).2)
  have hbB : ∏ i ∈ B, b (y i) ≠ 0 := prod_ne_zero_iff.mpr fun i hi h =>
    hy i (mem_filter.mp (hB hi)).1 (hab _ (haB i hi) h)
  have haD : ∏ i ∈ D, a (y i) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi h
    apply (mem_filter.mp (hD hi)).2
    rwa [he, LinearMap.mem_ker]
  have hp := coeff_prod_of_natDegree_le D (fun i => C (a (y i)) * X + C (b (y i))) 1
    (fun i _ => (natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans natDegree_X.le) (by simp)))
  simp only [mul_one, hd', coeff_add, coeff_C_mul, coeff_X_one, coeff_C_of_ne_zero one_ne_zero,
    add_zero] at hp
  have hBC : ∏ i ∈ B, (C (a (y i)) * X + C (b (y i))) = C (∏ i ∈ B, b (y i)) := by
    rw [_root_.map_prod]
    exact prod_congr rfl fun i hi => by simp [haB i hi]
  rw [signedCount_plane _ _ _ _ hab hc, prod_union hdis, hBC, coeff_C_mul, hp]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (mul_ne_zero hbB haD)

theorem plane_critical (hd : finrank (ZMod p) G = 2) (S : Finset ι) (y : ι → G)
    (hy : ∀ i ∈ S, y i ≠ 0) (hs : 2*p-1 ≤ S.card)
    (hout : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      p-1 ≤ (S.filter fun i => y i ∉ V).card) :
    ∃ Q ⊆ S, Q.card = 2*p-2 ∧ signedCount p y Q ≠ 0 := by
  by_cases hl : ∃ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 ∧
      p-1 ≤ (S.filter fun i => y i ∈ V).card
  · obtain ⟨V, hv, hV⟩ := hl
    exact signedCount_split S y hy hd V hv hV (hout V hv)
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
    refine slope_vanishing (T.erase i) (fun j => a (y j)) (fun j => b (y j)) ?_ _ ?_
    · intro j hj h1 h2
      exact hy j (hsub hj) (hinj _ _ (h1.trans (map_zero _).symm) (h2.trans (map_zero _).symm))
    · by_contra hn
      apply hmiss
      refine ⟨T.erase i, hsub, hlen, ?_⟩
      have hab (z : G) (h1 : a z = 0) (h2 : b z = 0) : z = 0 :=
        hinj _ _ (h1.trans (map_zero _).symm) (h2.trans (map_zero _).symm)
      rw [signedCount_plane _ _ _ _ hab hlen]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hn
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
