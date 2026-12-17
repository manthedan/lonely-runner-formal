module

public import RankThree.DensityBasis
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An initial set of positive density for the Alon–Dubiner argument.
We choose pairs until a prescribed number of sums is available. The
inductive target at step m is half the d-th power of (m+100)/100. -/

public section

namespace RankThree
open Finset Module

private theorem growth_budget {x d a b : ℕ} (hx : 1 ≤ x) (hd : d ≤ 3)
    (ha : x ^ d ≤ 2 * 100 ^ d * a) (hb : 7 * a ≤ x * b) :
    (x + 1) ^ d ≤ 2 * 100 ^ d * (a + b) := by
  have hpow : x * (x + 1) ^ d ≤ (x + 7) * x ^ d := by
    have h₁ : x ≤ x * x := Nat.le_mul_of_pos_left _ hx
    have h₂ : x * x ≤ x * x * x := Nat.le_mul_of_pos_right _ hx
    interval_cases d <;> nlinarith
  apply Nat.le_of_mul_le_mul_left _ hx
  calc
    _ ≤ (x + 7) * x ^ d := hpow
    _ ≤ (x + 7) * (2 * 100 ^ d * a) := Nat.mul_le_mul_left _ ha
    _ = 2 * 100 ^ d * (x * a + 7 * a) := by ring
    _ ≤ 2 * 100 ^ d * (x * a + x * b) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hb _)
    _ = _ := by ring

variable {p : ℕ} [Fact p.Prime] {G ι : Type} [AddCommGroup G]
  [Module (ZMod p) G] [Fintype G] [DecidableEq G] [DecidableEq ι]

private theorem construct_sums (hp : 10000 ≤ p) (hd : finrank (ZMod p) G ≤ 3)
    (a : ι → G) (S : Finset ι) (hs : p < S.card)
    (h : ∀ l : G →ₗ[ZMod p] ZMod p, l ≠ 0 → ∀ b, p < (S.filter fun i => l (a i) ≠ b).card)
    (m : ℕ) (hm : m ≤ p / 4) :
    ∃ T ⊆ S, T.card ≤ 2 * m ∧ ∃ k ≤ m, (m + 100) ^ finrank (ZMod p) G ≤
      2 * 100 ^ finrank (ZMod p) G * ((T.powersetCard k).image (fun t => ∑ i ∈ t, a i)).card := by
  let d := finrank (ZMod p) G
  induction m with
  | zero =>
    refine ⟨∅, empty_subset _, by simp, 0, le_rfl, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨T, hT, hTc, k, hk, hcard⟩ := ih (by omega)
    let Y := (T.powersetCard k).image (fun t => ∑ i ∈ t, a i)
    change (m + 100) ^ d ≤ 2 * 100 ^ d * Y.card at hcard
    by_cases hnext : (m + 1 + 100) ^ d ≤ 2 * 100 ^ d * Y.card
    · exact ⟨T, hT, by omega, k, by omega, hnext⟩
    let t := m / 100 + 2
    have hsize : 2 * Y.card < t ^ d := by
      by_contra! hsmall
      apply hnext
      calc
        _ ≤ (100 * t) ^ d := Nat.pow_le_pow_left (by unfold t; omega) _
        _ = 100 ^ d * t ^ d := mul_pow _ _ _
        _ ≤ 100 ^ d * (2 * Y.card) := Nat.mul_le_mul_left _ hsmall
        _ = _ := by ring
    have hY : Y.Nonempty := by
      apply card_pos.mp
      by_contra! hzero
      have hz : Y.card = 0 := by omega
      rw [hz, mul_zero] at hcard
      exact (Nat.pow_pos (show 0 < m + 100 by omega)).not_ge hcard
    obtain ⟨j, hj⟩ : (S \ T).Nonempty := by
      have := card_sdiff_add_card_eq_card hT
      exact card_pos.mp (by omega)
    obtain ⟨x, ⟨i, hi, rfl⟩, hshift⟩ := spanning_growth hd
      (show t ≤ p by unfold t; omega) Y hY hsize _ (span_after_erase a S T (by omega) h (a j))
    obtain ⟨his, hit⟩ := mem_sdiff.mp hi
    obtain ⟨hjs, hjt⟩ := mem_sdiff.mp hj
    refine ⟨insert i (insert j T), insert_subset his (insert_subset hjs hT), ?_,
      k + 1, by omega, ?_⟩
    · have := card_insert_le i (insert j T)
      have := card_insert_le j T
      omega
    · rw [show m.succ + 100 = m + 100 + 1 by omega]
      apply le_trans _ (Nat.mul_le_mul_left _ (grow_pair a T k hit hjt))
      apply growth_budget (by omega) hd hcard
      apply (Nat.mul_le_mul_left 7 hshift.le).trans
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold t; omega)

/-- A positive proportion of the group is represented using sets of positions
of one fixed size, with at most half of p positions reserved in total. -/
theorem initial_density (hp : 10000 ≤ p) (hd : Module.finrank (ZMod p) G ≤ 3)
    (a : ι → G) (S : Finset ι) (hs : p < S.card)
    (h : ∀ l : G →ₗ[ZMod p] ZMod p, l ≠ 0 → ∀ b, p < (S.filter fun i => l (a i) ≠ b).card) :
    ∃ T ⊆ S, T.card ≤ p / 2 ∧ ∃ k ≤ p / 4, Fintype.card G ≤
      10^15 * ((T.powersetCard k).image (fun t => ∑ i ∈ t, a i)).card := by
  obtain ⟨T, hT, hTc, k, hk, hcard⟩ := construct_sums hp hd a S hs h (p / 4) le_rfl
  refine ⟨T, hT, by omega, k, hk, ?_⟩
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  let d := finrank (ZMod p) G
  let n := ((T.powersetCard k).image (fun t => ∑ i ∈ t, a i)).card
  calc
    p ^ d ≤ (4 * (p / 4 + 100)) ^ d := Nat.pow_le_pow_left (by omega) _
    _ = 4 ^ d * (p / 4 + 100) ^ d := mul_pow _ _ _
    _ ≤ 4 ^ d * (2 * 100 ^ d * n) := Nat.mul_le_mul_left _ hcard
    _ = 2 * 400 ^ d * n := by rw [show 400 = 4 * 100 by rfl, mul_pow]; ring
    _ ≤ 10 ^ 15 * n := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 400) hd)).trans (by decide))

end RankThree
