module

public import RankThree.Outside
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Passing from short congruences to exact weights and then applying the
unit-block descent to all projected zero sums. -/

public section
namespace RankThree
open Finset
variable {G ι : Type} [AddCommGroup G] [DecidableEq ι] {p q A L : ℕ}
  [Fact p.Prime] [Module (ZMod p) G] {y : ι → G} {U S : Finset ι}
  {W : Submodule (ZMod p) G} {R : Fin 3 → Finset ι}

theorem weight_range (h : Reserves y U W S R) (hq : 200*L < q) (hl : 1 ≤ L) (ha : 1 ≤ A)
    (c : ι → ZMod (p*q)) (χ : G →+ ZMod (p*q)) (x : ι → ℤ) (f : Finset ι → ℤ)
    (hx : ∀ i ∈ S, (x i : ZMod (p*q)) = c i - χ (y i))
    (hb : ∀ I ⊆ S, I.card ≤ (A+90)*p → |∑ i ∈ I, x i| ≤ ((14*L*p : ℕ) : ℤ))
    (hf : ∀ J ⊆ U \ S, ∑ i ∈ J, y i ∈ W →
      |f J| ≤ ((15*L*p : ℕ) : ℤ) ∧ (f J : ZMod (p*q)) = ∑ i ∈ J, (c i - χ (y i)))
    (free : ∀ I ⊆ U, ∑ i ∈ I, y i = 0 → I.Nonempty → ∑ i ∈ I, c i ≠ 0)
    (short : ∀ I ⊆ U, ∑ i ∈ I, y i = 0 → I.Nonempty → I.card ≤ (2*A+200)*p →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ L ∧ (∑ i ∈ I, c i) = ↑(p*s))
    (blocks : ∀ I ⊆ U, A*p ≤ I.card →
      ∃ t ⊆ I, t.card = p ∧ ∑ i ∈ t, y i = 0 ∧ ∑ i ∈ t, c i = ↑p) :
    ∀ I ⊆ S, ∀ J ⊆ U \ S, (∑ i ∈ I, y i) + ∑ i ∈ J, y i = 0 → (I ∪ J).Nonempty →
      1 ≤ (∑ i ∈ I, x i) + f J ∧ (∑ i ∈ I, x i) + f J ≤ ((p*q - p : ℕ) : ℤ) := by
  have hp := (Fact.out : p.Prime).pos
  have he : 2 * ((30*(L*p) : ℕ) : ℤ) < ↑(p*q) := by
    have ht := Nat.mul_lt_mul_of_pos_right hq hp
    rw [Nat.mul_assoc, Nat.mul_comm q] at ht
    omega
  have hm (I : Finset ι) (hi : I ⊆ S) (J : Finset ι)
      (hz : (∑ i ∈ I, y i) + ∑ i ∈ J, y i = 0) : ∑ i ∈ J, y i ∈ W := by
    rw [eq_neg_of_add_eq_zero_right hz]
    exact W.neg_mem (h.sum_mem hi)
  have hmod (I : Finset ι) (hi : I ⊆ S) (J : Finset ι) (hj : J ⊆ U \ S)
      (hz : (∑ i ∈ I, y i) + ∑ i ∈ J, y i = 0) :
      (((∑ i ∈ I, x i) + f J : ℤ) : ZMod (p*q)) = ∑ i ∈ I ∪ J, c i := by
    rw [Int.cast_add, Int.cast_sum, sum_congr rfl (fun i ht => hx i (hi ht)),
      (hf J hj (hm I hi J hz)).2, sum_sub_distrib, sum_sub_distrib, ← map_sum, ← map_sum,
      eq_neg_of_add_eq_zero_right hz, map_neg, sum_union (disjoint_sdiff.mono hi hj)]
    ring
  refine no_wrap hp hq hl S (U \ S) ha y x f ?_ ?_ ?_
  · intro I hi hlen
    obtain ⟨t, ht, hc, hz, hsum⟩ := blocks I (hi.trans h.subset) hlen.le
    refine ⟨t, ht, hc, hz, small_unique he ?_ ?_ ?_⟩
    · have hxb := hb t (ht.trans hi) (by rw [Nat.add_mul]; omega)
      rw [Nat.mul_assoc] at hxb
      omega
    · have := Nat.mul_le_mul_right p hl
      rw [one_mul] at this
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      omega
    · rw [Int.cast_sum, sum_congr rfl (fun i hi' => hx i (hi (ht hi'))),
        sum_sub_distrib, ← map_sum, hz, map_zero, sub_zero, hsum, Int.cast_natCast]
  · intro I hi J hj hz hn
    rw [hmod I hi J hj hz]
    exact free _ (union_subset (hi.trans h.subset) (hj.trans sdiff_subset))
      (by rw [sum_union (disjoint_sdiff.mono hi hj), hz]) hn
  · intro I hi J hj hz hn hlen
    have hcard := card_le_card hj
    rw [card_sdiff_of_subset h.subset] at hcard
    have hbound : (I ∪ J).card ≤ (2*A+200)*p := by
      have := h.exceptions
      rw [card_union_of_disjoint (disjoint_sdiff.mono hi hj), Nat.add_mul, Nat.mul_assoc]
      omega
    obtain ⟨s, hs, hs', he'⟩ := short _ (union_subset (hi.trans h.subset) (hj.trans sdiff_subset))
      (by rw [sum_union (disjoint_sdiff.mono hi hj), hz]) hn hbound
    refine ⟨s, hs, hs', small_unique he ?_ ?_ ?_⟩
    · have hxb := hb I hi (by rw [Nat.add_mul]; omega)
      have hfb := (hf J hj (hm I hi J hz)).1
      rw [Nat.mul_assoc] at hxb hfb
      exact (abs_add_le _ _).trans (by omega)
    · have := Nat.mul_le_mul_right p hs'
      rw [Nat.mul_comm s] at this
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      omega
    · rw [hmod I hi J hj hz, he', Int.cast_natCast]

end RankThree
