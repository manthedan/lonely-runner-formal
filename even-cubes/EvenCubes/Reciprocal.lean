module

public import EvenCubes.Eligible

/-! # The two tests on the sum of reciprocals

The same second factorial moment used for eligibility in §2 suffices
here. We keep a little more slack in the bound on the integral in §6.
-/

@[expose] public section
namespace EvenCubes.Reciprocal
open Finset Eligible Tail

def primes (L : ℕ) := (Icc 5 L).filter Nat.Prime

def good (L x : ℕ) : Prop :=
  (∀ p ∈ primes L, ¬ p^5 ∣ x) ∧
    mass (hits ((primes L).erase 5) x) ≤ (if 5 ∣ x then 1/25 else 1/5)

instance (L x : ℕ) : Decidable (good L x) := by unfold good; infer_instance

def invR (L x : ℕ) : ℚ :=
  ∏ p ∈ hits (primes L) x, (p : ℚ) / (p - 1)

def tail (L : ℕ) := (primes L).filter (24 ≤ ·)

variable {L p M : ℕ}

lemma five_mem (hL : 23 ≤ L) : 5 ∈ primes L :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,by decide⟩

lemma prime_spec (hp : p ∈ primes L) : p.Prime ∧ 5 ≤ p ∧ p ≤ L :=
  ⟨(mem_filter.mp hp).2, mem_Icc.mp (mem_filter.mp hp).1⟩

lemma head_mem (hL : 23 ≤ L) (hp : p ∈ head) : p ∈ primes L := by
  obtain ⟨h,h',h''⟩ := head_spec hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,h⟩

lemma tail_spec (hp : p ∈ tail L) : p.Prime ∧ 24 ≤ p :=
  ⟨(prime_spec (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩

lemma split_primes (hL : 23 ≤ L) : (primes L).erase 5 = head ∪ tail L := by
  ext p
  rw [mem_erase, mem_union, ← head_eq]
  simp only [tail, primes, mem_filter, mem_Icc]
  by_cases h : p = 6
  · subst p
    simp [show ¬Nat.Prime 6 by decide]
  grind

lemma disjoint_primes (L : ℕ) : Disjoint head (tail L) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have := (head_spec hp).2.2
  have := (tail_spec hq).2
  omega

lemma split_mass (hL : 23 ≤ L) (x : ℕ) :
    mass (hits ((primes L).erase 5) x) = mass (hits head x) + mass (hits (tail L) x) := by
  unfold mass hits
  rw [split_primes hL, filter_union, sum_union
    ((disjoint_primes L).mono (filter_subset ..) (filter_subset ..))]

def maskLoss (c : ℚ) :=
  ∑ u ∈ head.powerset, weight u * bound (c - mass u)

set_option maxHeartbeats 3000000 in
theorem fifth_mask : maskLoss (1/5) < 57/1000 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem small_mask : maskLoss (1/25) < 525/1000 := by decide +kernel

/-- The conditional loss given a fixed divisibility condition on five.
Use only marginal and pair counts for the remaining primes above 23. -/
theorem conditional_loss (s : Finset ℕ) (L : ℕ)
    (m c : ℚ) (h₀ : ∀ u ∈ head.powerset, ((s.filter fun x => hits head x = u).card : ℚ)
      ≤ m * weight u)
    (h₁ : ∀ u ∈ head.powerset, ∀ p ∈ tail L,
      ((s.filter fun x => hits head x = u ∧ p ∈ hits (tail L) x).card : ℚ) ≤ m * weight u / p)
    (h₂ : ∀ u ∈ head.powerset, ∀ p ∈ tail L, ∀ q ∈ tail L, q ≠ p →
      ((s.filter fun x => hits head x = u ∧ p ∈ hits (tail L) x ∧ q ∈ hits (tail L) x).card : ℚ)
        ≤ m * weight u / p / q)
    (hbad : ∀ x ∈ s, c < mass (hits head x) + mass (hits (tail L) x)) :
    (s.card : ℚ) ≤ m * maskLoss c := by
  have hmap : Set.MapsTo (hits head) (s : Set ℕ) (head.powerset : Set (Finset ℕ)) :=
    fun _ _ ↦ mem_powerset.mpr (filter_subset ..)
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum, maskLoss, mul_sum]
  refine sum_le_sum fun u hu ↦ ?_
  rw [← mul_assoc]
  refine event_bound _ (tail L) (hits (tail L)) (fun _ hp => tail_spec hp)
    (fun _ _ => filter_subset ..) _ _ (h₀ u hu) ?_ ?_ ?_
  · intro p hp
    simpa [filter_filter] using h₁ u hu p hp
  · intro p hp q hq hne
    simpa [filter_filter] using h₂ u hu p hp q hq hne
  · intro x hx
    obtain ⟨h, rfl⟩ := mem_filter.mp hx
    exact sub_lt_iff_lt_add'.mpr (hbad x h)

end EvenCubes.Reciprocal
