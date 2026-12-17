module

public import RankThree.Reduction
public import RankThree.ShortCancel

/-! Reduce the upper bound to high-degree weighted cancellation in a line
or plane. The problem is stated directly in terms of an ambient subspace
so no basis for its quotient has to be chosen. -/
@[expose] public section
namespace RankThree
open Finset Module
open scoped Classical

def HighCancellation (p q : ℕ) [Fact p.Prime] : Prop :=
  ∀ {ι : Type} (W : Submodule (ZMod p) (Space p)), W ≠ ⊥ →
  ∀ (T : Finset ι), T.card ≤ 90*p →
  ∀ (y : ι → Space p), (∀ i ∈ T, y i ∉ W) →
  ∀ (f : Finset ι → ℤ) (c : ι → ZMod (p*q)),
    (∀ J ⊆ T, ∑ i ∈ J, y i ∈ W →
      |f J| ≤ ((15*weightLimit*p : ℕ) : ℤ) ∧ (f J : ZMod (p*q)) = ∑ i ∈ J, c i) →
  ∀ (d : ℕ), p ≤ d → ∀ (F : Space p × ℤ → ZMod p), DiffDegree d F →
    d + (3 - finrank (ZMod p) W)*(p-1) < T.card →
    ∑ J ∈ T.powerset, (if (∑ i ∈ J, y i) ∈ W then
      (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0

variable {p q : ℕ} [Fact p.Prime]

theorem force_of_cancellation {ι : Type} [DecidableEq ι]
    (hq : 200*weightLimit < q) (hc : HighCancellation p q)
    (a : ι → ZMod p × ZMod p × ZMod (p*q)) (U : Finset ι)
    (hU : U.card = p*q + 2*p - 2) :
    ∃ t ⊆ U, t.Nonempty ∧ ∑ i ∈ t, a i = 0 := by
  by_contra! hfree
  have hp := (Fact.out : p.Prime).two_le
  have hsize : q*p ≤ U.card := by rw [Nat.mul_comm]; omega
  have hL : 1 ≤ weightLimit := by decide
  let y := fun i => project (a i)
  have hd : finrank (ZMod p) (Space p) = 3 := by simp [Space, finrank_prod]
  obtain ⟨W, S, R, hr⟩ := exists_reserves hd.le y U
  have hw := nonzero_space (by omega) a hsize hfree hr
  obtain ⟨c, hne, hs, hblock⟩ := normalized_scale (b := 2*packLimit + 200)
    (by omega : 0 < p) (by omega : 0 < q)
    (by unfold weightLimit packLimit at hq; unfold packLimit; omega)
    (by unfold packLimit; omega) (alonDubiner y) hfree hsize
  have hshort (I : Finset ι) (hi : I ⊆ U) (hz : ∑ i ∈ I, y i = 0)
      (hn : I.Nonempty) (hlen : I.card ≤ (2*packLimit+200)*p) :
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ weightLimit ∧ (∑ i ∈ I, c i) = ↑(p*s) := by
    obtain ⟨s, h1, h2, h3⟩ := hs I hi hz hn hlen
    exact ⟨s, h1, h2.trans (by unfold weightLimit packLimit; omega), h3⟩
  have hsmall (I : Finset ι) (hi : I ⊆ U) (hlen : I.card ≤ (2*packLimit+200)*p)
      (hz : ∑ i ∈ I, y i = 0) :
      ∃ z : ℤ, |z| ≤ ((weightLimit*p : ℕ) : ℤ) ∧ (z : ZMod (p*q)) = ∑ i ∈ I, c i := by
    rcases I.eq_empty_or_nonempty with rfl | hn
    · exact ⟨0, by rw [abs_zero]; omega, by simp⟩
    obtain ⟨s, _, h2, h3⟩ := hshort I hi hz hn hlen
    refine ⟨↑(p*s), ?_, by rw [Int.cast_natCast, h3]⟩
    rw [abs_of_nonneg (by omega), Nat.mul_comm p]
    exact_mod_cast Nat.mul_le_mul_right p h2
  obtain ⟨χ, x, hx, hb⟩ := inside_labels (A := packLimit) hr c hq hsmall
  obtain ⟨f, h0, hf⟩ := outside_lift hr c χ x hx hb hsmall
  have hrange := weight_range hr hq hL (by decide : 1 ≤ packLimit) c χ x f
    hx hb hf hne hshort hblock
  have hcard := card_sdiff_add_card_eq_card hr.subset
  apply alternating_contradiction W hd (by omega : 1 ≤ q) S (U \ S) disjoint_sdiff
    (by omega) y (fun i hi => (hr.inside i (hr.subset hi)).mp hi) x f h0 hrange
  intro d F hF hdeg
  rcases lt_or_ge d p with hlt | hge
  · exact short_cancel W hd (by omega : 1 ≤ q) _ y f (fun i => c i - χ (y i))
      (fun J hj hz => (hf J hj hz).2) d F hF hdeg hlt
  refine hc W hw _ (by have := hr.exceptions; omega) y ?_ f _ hf d hge F hF hdeg
  intro i hi hmem
  exact (mem_sdiff.mp hi).2 ((hr.inside i (mem_sdiff.mp hi).1).mpr hmem)

theorem equality_of_cancellation (hq : 200*weightLimit < q) (hc : HighCancellation p q) :
    davenport (ZMod p × ZMod p × ZMod (p*q)) = p*q + 2*p - 2 := by
  apply le_antisymm _ (lower_bound p q Fact.out (by omega))
  apply davenport_le
  intro a
  obtain ⟨t, _, ht, hz⟩ := force_of_cancellation hq hc a univ (by simp)
  exact ⟨t, ht, hz⟩

end RankThree
