module

public import Mathlib

@[expose] public section

namespace EvenCubes

open Finset

/-- Every complete period contributes the same number of solutions. -/
theorem count_periods (P : ℕ → Prop) [DecidablePred P] (n k : ℕ)
    (hp : Function.Periodic P n) :
    ((range (n * k)).filter P).card = ((range n).filter P).card * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd := Ico_disjoint_Ico_consecutive 0 (n * k) (n * k + n)
    rw [Nat.mul_succ, Nat.mul_succ, ← Nat.Ico_zero_eq_range (n * k + n),
      ← Ico_union_Ico_eq_Ico (Nat.zero_le (n * k)) (Nat.le_add_right _ n),
      filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
      Nat.Ico_zero_eq_range, ih, Nat.filter_Ico_card_eq_of_periodic _ _ _ hp,
      Nat.count_eq_card_filter_range]

/-- Divisibility by the primes in `s` can be prescribed independently on the
multiples of `d` in a complete interval of length `N`. -/
theorem sieve (N d : ℕ) (s u : Finset ℕ) (hd : d ∣ N) (hd0 : 0 < d)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ N ∧ ¬p ∣ d) :
    (((range N).filter fun x => d ∣ x ∧ ∀ p ∈ s, (p ∣ x ↔ p ∈ u)).card : ℚ) =
      (N : ℚ) / d * ∏ p ∈ s, (if p ∈ u then 1 else (p : ℚ) - 1) / p := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    obtain ⟨k, rfl⟩ := hd
    have hper : Function.Periodic (fun x => d ∣ x) d := by
      intro x
      exact propext Nat.dvd_add_self_right
    have hzero : ((range d).filter fun x => d ∣ x) = {0} := by
      ext x
      rw [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hlt, hdvd⟩
        by_contra h
        exact hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdvd)
      · rintro rfl
        exact ⟨hd0, dvd_zero _⟩
    simp only [notMem_empty, false_implies, forall_const, and_true, prod_empty, mul_one,
      count_periods _ _ _ hper, hzero, card_singleton, one_mul, Nat.cast_mul]
    field_simp
  | @insert p s hps ih =>
    rw [forall_mem_insert] at hs
    obtain ⟨⟨hp, hpN, hpd⟩, hs⟩ := hs
    have hcop := hp.coprime_iff_not_dvd.mpr hpd
    have hs' : ∀ q ∈ s, q.Prime ∧ q ∣ N ∧ ¬q ∣ p * d := by
      intro q hq
      obtain ⟨hprime, hN, hnd⟩ := hs q hq
      refine ⟨hprime, hN, ?_⟩
      rw [hprime.dvd_mul, hp.dvd_iff_eq hprime.ne_one]
      exact not_or.mpr ⟨fun he => hps (he ▸ hq), hnd⟩
    let A := (range N).filter fun x => d ∣ x ∧ ∀ q ∈ s, (q ∣ x ↔ q ∈ u)
    have hA : (A.card : ℚ) = (N : ℚ) / d *
        ∏ q ∈ s, (if q ∈ u then 1 else (q : ℚ) - 1) / q := ih d hd hd0 hs
    have hB : ((range N).filter fun x => d ∣ x ∧ ∀ q ∈ insert p s, (q ∣ x ↔ q ∈ u)) =
        A.filter (fun x => p ∣ x ↔ p ∈ u) := by
      ext x
      simp only [A, mem_filter, forall_mem_insert]
      tauto
    have hD : (A.filter (fun x => p ∣ x)) =
        ((range N).filter fun x => p * d ∣ x ∧ ∀ q ∈ s, (q ∣ x ↔ q ∈ u)) := by
      ext x
      have he : p * d ∣ x ↔ p ∣ x ∧ d ∣ x :=
        ⟨fun h => ⟨(Nat.dvd_mul_right p d).trans h, (Nat.dvd_mul_left d p).trans h⟩,
          fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [A, mem_filter, he]
      tauto
    have hcount := ih (p * d) (hcop.mul_dvd_of_dvd_of_dvd hpN hd) (Nat.mul_pos hp.pos hd0) hs'
    rw [← hD, Nat.cast_mul] at hcount
    rw [hB, prod_insert hps]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    by_cases hpu : p ∈ u
    · simp only [hpu, iff_true, ite_true, hcount]
      field_simp
    · have hsplit := congrArg (Nat.cast : ℕ → ℚ)
        (card_filter_add_card_filter_not (s := A) (fun x => p ∣ x))
      rw [Nat.cast_add, hcount, hA] at hsplit
      simp only [hpu, iff_false, ite_false]
      rw [eq_sub_of_add_eq' hsplit]
      field_simp

end EvenCubes
