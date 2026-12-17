module

public import EvenCubes.ReciprocalCount
public import EvenCubes.Euler

/-! # The two sets omitted by the integral test -/

@[expose] public section
namespace EvenCubes.Reciprocal
open Finset Eligible Tail

variable {M L : ℕ}

private lemma fifth_sum (hL : 23 ≤ L) :
    ∑ p ∈ primes L, 1 / (p : ℚ)^5 < 14 / 10000 := by
  rw [← add_sum_erase (primes L) (fun p : ℕ => 1 / (p : ℚ)^5) (five_mem hL)]
  have h : ∀ p ∈ (primes L).erase 5, 7 ≤ p := by
    intro p hp
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    obtain ⟨hpr,h5,_⟩ := prime_spec hp
    have h6 : p ≠ 6 := by rintro rfl; exact absurd hpr (by decide)
    omega
  rw [show ((5 : ℕ) : ℚ) = 5 by norm_num]
  linarith [fifth_power_tail _ h]

lemma fifth_count (hL : 23 ≤ L) (hM : ∀ p ∈ primes L, p^5 ∣ M) :
    (((range M).filter fun x => ∃ p ∈ primes L, p^5 ∣ x).card : ℚ) ≤ M * (14/10000 : ℚ) := by
  let T := fun p : ℕ => (range M).filter fun x => p^5 ∣ x
  have hsub : ((range M).filter fun x => ∃ p ∈ primes L, p^5 ∣ x) ⊆
      (primes L).biUnion T := by
    intro x hx
    obtain ⟨hl,p,hp,hd⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hl,hd⟩⟩
  have hle := (card_le_card hsub).trans card_biUnion_le
  apply le_trans (Nat.cast_le.mpr hle)
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fifth_sum hL).le (Nat.cast_nonneg M))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [mul_one_div, ← Nat.cast_pow]
  exact (divisor_count (hM p hp) (pow_pos (prime_spec hp).1.pos _)).le

private lemma trial_count (h5 : 5 ∣ M) (b : Bool) :
    (((range M).filter (trial b)).card : ℚ) = M * prob b := by
  have h := divisor_count h5 (by decide)
  cases b
  · have h' := congrArg (Nat.cast : ℕ → ℚ)
      (card_filter_add_card_filter_not (s := range M) (5 ∣ ·))
    rw [Nat.cast_add, card_range, h] at h'
    unfold trial
    norm_num [prob] at *
    linarith
  · unfold trial
    norm_num [prob] at *
    linarith

def passed (M L : ℕ) (b : Bool) := (range M).filter fun x => trial b x ∧ good L x

private lemma passed_count (hL : 23 ≤ L) (hM : ∀ p ∈ primes L, p^5 ∣ M) (b : Bool) :
    (M : ℚ) * prob b ≤ (passed M L b).card +
      M * prob b * maskLoss (if b then 1/25 else 1/5) + M * (14/10000 : ℚ) := by
  nth_rw 1 [← trial_count (prime_dvd hM (five_mem hL)) b]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (reciprocal_bad hL hM b _))
    (fifth_count hL hM))
  rw [← Nat.cast_add, ← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans ?_ (Nat.add_le_add_right (card_union_le ..) _)
  refine le_trans ?_ (card_union_le ..)
  apply card_le_card
  intro x hx
  obtain ⟨hl,hb⟩ := mem_filter.mp hx
  by_cases h : ∃ p ∈ primes L, p^5 ∣ x
  · exact mem_union_right _ (mem_filter.mpr ⟨hl,h⟩)
  push Not at h
  apply mem_union_left
  by_cases hs : (if b then 1/25 else 1/5) < mass (hits ((primes L).erase 5) x)
  · exact mem_union_right _ (mem_filter.mpr ⟨hl,hb,hs⟩)
  refine mem_union_left _ (mem_filter.mpr ⟨hl,hb,h,?_⟩)
  simpa only [show 5 ∣ x ↔ b = true from hb] using le_of_not_gt hs

lemma passed_lower (hL : 23 ≤ L) (hM : ∀ p ∈ primes L, p^5 ∣ M) :
    753/1000 * (M : ℚ) ≤ (passed M L false).card ∧
    93/1000 * (M : ℚ) ≤ (passed M L true).card := by
  constructor
  · have h := passed_count hL hM false
    simp only [prob, Bool.false_eq_true, ↓reduceIte] at h
    linarith [mul_le_mul_of_nonneg_left fifth_mask.le (Nat.cast_nonneg (α := ℚ) M)]
  · have h := passed_count hL hM true
    simp only [prob, ↓reduceIte] at h
    linarith [mul_le_mul_of_nonneg_left small_mask.le (Nat.cast_nonneg (α := ℚ) M)]

/-- More than seven tenths of all residues pass and avoid five. -/
theorem good_mass [NeZero M] (hL : 23 ≤ L) (hM : ∀ p ∈ primes L, p^5 ∣ M) :
    7/10 * (M : ℚ) < (univ.filter fun x : ZMod M => ¬5 ∣ x.val ∧ good L x.val).card := by
  refine lt_of_lt_of_le ?_ (le_trans (passed_lower hL hM).1 (Nat.cast_le.mpr ?_))
  · have h : 0 < (M : ℚ) := by exact_mod_cast NeZero.pos M
    linarith
  apply card_le_card_of_injOn (Nat.cast : ℕ → ZMod M)
  · intro x hx
    obtain ⟨hx,h5,hg⟩ := mem_filter.mp hx
    rw [SetLike.mem_coe, mem_filter, ZMod.val_natCast_of_lt (mem_range.mp hx)]
    exact ⟨mem_univ _, by simpa [trial] using h5, hg⟩
  · intro x hx y hy he
    have h := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hy).1)] at h

end EvenCubes.Reciprocal
