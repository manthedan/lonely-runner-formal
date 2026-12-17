module

public import RankThree.Cocycle
import Mathlib.Tactic.Linarith

/-! The range of the lifted weight. A unit block in every large subset
allows descent by exactly p. A first crossing of the upper boundary would
give a nonempty zero set of weight pq. -/
public section
namespace RankThree
open Finset

variable {G ι : Type} [AddCommGroup G] [DecidableEq ι] {p q A L : ℕ}

theorem no_wrap (hp : 0 < p) (hq : 200 * L < q) (hL : 1 ≤ L)
    (S T : Finset ι) (hA : 1 ≤ A) (y : ι → G) (x : ι → ℤ) (f : Finset ι → ℤ)
    (blocks : ∀ I ⊆ S, A*p < I.card →
      ∃ t ⊆ I, t.card = p ∧ ∑ i ∈ t, y i = 0 ∧ ∑ i ∈ t, x i = (p : ℤ))
    (free : ∀ I ⊆ S, ∀ J ⊆ T, (∑ i ∈ I, y i) + ∑ i ∈ J, y i = 0 →
      (I ∪ J).Nonempty → (((∑ i ∈ I, x i) + f J : ℤ) : ZMod (p*q)) ≠ 0)
    (short : ∀ I ⊆ S, ∀ J ⊆ T, (∑ i ∈ I, y i) + ∑ i ∈ J, y i = 0 →
      (I ∪ J).Nonempty → I.card ≤ A*p →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ L ∧ (∑ i ∈ I, x i) + f J = ((p*s : ℕ) : ℤ)) :
    ∀ I ⊆ S, ∀ J ⊆ T, (∑ i ∈ I, y i) + ∑ i ∈ J, y i = 0 → (I ∪ J).Nonempty →
      1 ≤ (∑ i ∈ I, x i) + f J ∧ (∑ i ∈ I, x i) + f J ≤ ((p*q - p : ℕ) : ℤ) := by
  have aux (I : Finset ι) (hi : I ⊆ S) (J : Finset ι) (hj : J ⊆ T)
      (hz : (∑ i ∈ I, y i) + ∑ i ∈ J, y i = 0) (hne : (I ∪ J).Nonempty) :
      ∃ s : ℕ, 1 ≤ s ∧ s < q ∧ (∑ i ∈ I, x i) + f J = ((p*s : ℕ) : ℤ) := by
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      by_cases h : I.card ≤ A*p
      · obtain ⟨s, hs, hl, he⟩ := short I hi J hj hz hne h
        exact ⟨s, hs, by omega, he⟩
      obtain ⟨t, ht, hc, hy, hx⟩ := blocks I hi (by omega)
      have ht' := sdiff_ssubset ht (card_pos.mp (hc.symm ▸ hp))
      have hz' : (∑ i ∈ I \ t, y i) + ∑ i ∈ J, y i = 0 := by
        rw [← sum_sdiff ht] at hz
        simpa only [hy, add_zero] using hz
      have hne' : (I \ t ∪ J).Nonempty := by
        apply Nonempty.mono subset_union_left
        apply card_pos.mp
        have := card_sdiff_add_card_eq_card ht
        by_contra! h0
        have := Nat.mul_le_mul_right p hA; rw [one_mul] at this
        omega
      obtain ⟨s, hs, hl, he⟩ := ih _ ht' (ht'.1.trans hi) hz' hne'
      have he' : (∑ i ∈ I, x i) + f J = ((p*(s+1) : ℕ) : ℤ) := by
        rw [← sum_sdiff ht, hx, add_right_comm, he, Nat.mul_succ, Nat.cast_add]
      refine ⟨s+1, by omega, ?_, he'⟩
      by_contra! hq'
      apply free I hi J hj hz hne
      rw [he', show s+1 = q by omega, Int.cast_natCast, ZMod.natCast_self]
  intro I hi J hj hz hn
  obtain ⟨s, hs, hl, he⟩ := aux I hi J hj hz hn
  rw [he]
  have := Nat.mul_le_mul_left p hl
  rw [Nat.mul_succ] at this
  have := Nat.mul_pos hp hs
  omega

end RankThree
