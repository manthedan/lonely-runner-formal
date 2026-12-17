module

public import RankThree.InsideDefect
import Mathlib.Tactic.Ring

/-! Short subsets of the inside positions have uniformly small integer labels.
We first bound their residues, then lift along prefixes. -/

public section
namespace RankThree
open Finset

variable {ι : Type} [DecidableEq ι] {e L : ℕ} {M : ℤ} {S : Finset ι}

/-- Bounds on all short sums modulo e persist for the same sums in the integers. -/
private theorem lift_prefix (hM : 0 ≤ M) (he : 4*M < e) (hL : 1 ≤ L)
    (a : ι → ZMod e) (h : ∀ I ⊆ S, I.card ≤ L →
      ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = ∑ i ∈ I, a i) :
    ∃ x : ι → ℤ, (∀ i ∈ S, (x i : ZMod e) = a i) ∧
      ∀ I ⊆ S, I.card ≤ L → |∑ i ∈ I, x i| ≤ M := by
  have h1 (i) : ∃ z : ℤ, |z| ≤ M ∧ (i ∈ S → (z : ZMod e) = a i) := by
    by_cases hi : i ∈ S
    · obtain ⟨u, hu, eu⟩ := h {i} (singleton_subset_iff.mpr hi) (by simpa)
      exact ⟨u, hu, fun _ => by simpa using eu⟩
    · exact ⟨0, by simpa, fun h' => (hi h').elim⟩
  choose x hx hxe using h1
  refine ⟨x, hxe, ?_⟩
  intro I hi hc
  induction I using Finset.induction_on with
  | empty => simpa
  | @insert i I hni ih =>
    obtain ⟨u, hu, eu⟩ := h _ hi hc
    have eq : (u : ZMod e) = ↑(∑ j ∈ insert i I, x j) := by
      rw [Int.cast_sum, eu]
      exact (sum_congr rfl fun j hj => hxe j (hi hj)).symm
    have hprev := ih ((subset_insert _ _).trans hi) ((card_le_card (subset_insert _ _)).trans hc)
    have hstep : |∑ j ∈ insert i I, x j| ≤ 2*M := by
      rw [sum_insert hni]
      exact (abs_add_le _ _).trans (by have := hx i; omega)
    rwa [← small_unique (M := 2*M) (by omega) (hu.trans (by omega)) hstep eq]

variable {p q A : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G] [Fintype G]
    [Module (ZMod p) G] {U : Finset ι} {W : Submodule (ZMod p) G}
    {R : Fin 3 → Finset ι} {y : ι → G}

omit [Fintype G] in
private theorem completion (hr : Reserves y U W S R) (c : ι → ZMod e)
    (hshort : ∀ I ⊆ S, I.card ≤ L + 9*p → ∑ i ∈ I, y i = 0 →
      ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = ∑ i ∈ I, c i)
    (χ : G →+ ZMod e) (j : Fin 3)
    (hrep : ∀ w ∈ W, ∃ T ⊆ R j, (∑ i ∈ T, y i) = w ∧
      ∃ z : ℤ, |z| ≤ 6*M ∧ (z : ZMod e) = (∑ i ∈ T, c i) - χ w)
    (I : Finset ι) (hi : I ⊆ S) (hc : I.card ≤ L) (hd : Disjoint I (R j)) :
    ∃ z : ℤ, |z| ≤ 7*M ∧ (z : ZMod e) = ∑ i ∈ I, (c i - χ (y i)) := by
  have hw : -(∑ i ∈ I, y i) ∈ W :=
    W.neg_mem (W.sum_mem fun i h => (hr.inside _ (hr.subset (hi h))).mp (hi h))
  obtain ⟨T, ht, he, v, hv, ev⟩ := hrep _ hw
  have hit := hd.mono_right ht
  have hct := (card_le_card ht).trans (hr.size j)
  obtain ⟨u, hu, eu⟩ := hshort _ (union_subset hi (ht.trans (hr.contained j)))
    ((card_union_le _ _).trans (Nat.add_le_add hc hct)) (by rw [sum_union hit, he, add_neg_cancel])
  refine ⟨u-v, ?_, ?_⟩
  · simp only [abs_le] at hu hv ⊢
    omega
  · rw [Int.cast_sub, eu, ev, sum_union hit, map_neg, sum_sub_distrib, ← map_sum]
    ring

theorem inside_aux (hr : Reserves y U W S R) (c : ι → ZMod e)
    (hp : p ∣ e) (he : 56*M < e) (hm : 0 ≤ M) (hl : 1 ≤ L) (hl' : 18*p ≤ L)
    (hshort : ∀ I ⊆ S, I.card ≤ L + 9*p → ∑ i ∈ I, y i = 0 →
      ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = ∑ i ∈ I, c i) :
    ∃ (χ : G →+ ZMod e) (x : ι → ℤ), (∀ i ∈ S, (x i : ZMod e) = c i - χ (y i)) ∧
      ∀ I ⊆ S, I.card ≤ L → |∑ i ∈ I, x i| ≤ 14*M := by
  obtain ⟨P, T, hP, hz, ht, ha⟩ := hr.representatives
  let F := fun j w => ∑ i ∈ T j w, c i
  obtain ⟨χ, hχ⟩ := Reserves.character hp (by omega : 16*M < e) F
    (by simp [F, hz]) (hr.triple c (fun t h hh => hshort t h (by omega)) P T ht ha)
  have h (j : Fin 3) (hj : j = 0 ∨ j = 1) := completion hr c hshort χ j
    (fun w hw => ⟨T j w, ht j w, (ha j w).trans (hP w hw), hχ j hj w⟩)
  refine ⟨χ, lift_prefix (M := 14*M) (by omega) (by omega) hl
    (fun i => c i - χ (y i)) ?_⟩
  intro I hi hc
  obtain ⟨u, hu, eu⟩ := h 0 (.inl rfl) (I \ R 0) (sdiff_subset.trans hi)
    ((card_le_card sdiff_subset).trans hc) sdiff_disjoint
  obtain ⟨v, hv, ev⟩ := h 1 (.inr rfl) (I ∩ R 0) (inter_subset_left.trans hi)
    ((card_le_card inter_subset_left).trans hc)
    ((hr.disjoint (show (0 : Fin 3) ≠ 1 by decide)).mono_left inter_subset_right)
  refine ⟨u+v, (abs_add_le _ _).trans (by omega), ?_⟩
  rw [Int.cast_add, eu, ev, ← sum_union (sdiff_disjoint.mono_right inter_subset_right),
    sdiff_union_inter]

/-- Integer labels on all inside positions, with the bounds of §3 of the main paper. -/
theorem inside_labels (hr : Reserves y U W S R) (c : ι → ZMod (p*q))
    (hq : 200 * (3*(A+(2*A+200))) < q)
    (hshort : ∀ I ⊆ U, I.card ≤ (2*A+200)*p → ∑ i ∈ I, y i = 0 →
      ∃ z : ℤ, |z| ≤ ((3*(A+(2*A+200))*p : ℕ) : ℤ) ∧ (z : ZMod (p*q)) = ∑ i ∈ I, c i) :
    ∃ (χ : G →+ ZMod (p*q)) (x : ι → ℤ), (∀ i ∈ S, (x i : ZMod (p*q)) = c i - χ (y i)) ∧
      ∀ I ⊆ S, I.card ≤ (A+90)*p → |∑ i ∈ I, x i| ≤ ((14*(3*(A+(2*A+200)))*p : ℕ) : ℤ) := by
  have hp := (Fact.out : p.Prime).pos
  rw [Nat.mul_assoc 14, Nat.cast_mul 14, Nat.cast_ofNat]
  apply inside_aux hr c (dvd_mul_right _ _)
  · have h : 56 * (3*(A+(2*A+200))) < q := (Nat.mul_le_mul_right _ (by decide : 56 ≤ 200)).trans_lt hq
    have hh := Nat.mul_lt_mul_of_pos_right h hp
    rw [Nat.mul_assoc, Nat.mul_comm q] at hh
    exact_mod_cast hh
  · exact Nat.cast_nonneg _
  · exact Nat.mul_pos (by omega) hp
  · exact Nat.mul_le_mul_right p (by omega)
  · intro I hi hc
    apply hshort I (hi.trans hr.subset)
    rw [← Nat.add_mul] at hc
    exact hc.trans (Nat.mul_le_mul_right p (by omega))

end RankThree
