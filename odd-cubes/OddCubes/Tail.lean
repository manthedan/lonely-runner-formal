module

public import Mathlib

/-!
# Numerical estimates for eligible classes, §§2–3

The head consists of six prime divisibility tests. The tail is bounded by
sieving with the first five primes and rounding each summand upwards.
-/

@[expose] public section

namespace OddCubes.Tail

open Finset

/-- The primes in the finite list of tests. -/
def head : Finset ℕ := {7, 11, 13, 17, 19, 23}

theorem head_eq : (Icc 7 23).filter Nat.Prime = head := by decide +kernel

/-- Probability of a specified subset of the six primes occurring. -/
def weight (s : Finset ℕ) : ℚ :=
  ∏ p ∈ head, (if p ∈ s then 1 else (p : ℚ) - 1) / p

/-- Remaining allowance for the reciprocal sum. -/
def allowance (s : Finset ℕ) : ℚ := 1 / 6 - ∑ p ∈ s, 1 / (p : ℚ)

/-- Upper bound for the expected reciprocal sum beyond the head. -/
def t : ℚ := 9 / 1000

/-- Apply only the moment bounds with strictly positive denominators. -/
def bound (r : ℚ) : ℚ :=
  let first := if 0 < r then min 1 (t / r) else 1
  if 1 / 24 < r then min first (t * t / (r * (r - 1 / 24))) else first

set_option maxHeartbeats 2000000 in
theorem weight_sum : ∑ s ∈ head.powerset, weight s = 1 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem mask_bound :
    ∑ s ∈ head.powerset, weight s * bound (allowance s) < 1 / 10 := by decide +kernel

private def charge (p : ℕ) : ℕ :=
  if p.Coprime 2310 then 100000000 / (p * p) + 1 else 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem charge_sum : ∑ p ∈ Icc 24 3000, charge p = 864609 := by decide +kernel

private theorem tail_coprime {p : ℕ} (hp : p.Prime) (h : 24 ≤ p) : p.Coprime 2310 := by
  rw [hp.coprime_iff_not_dvd, show 2310 = 2 * 3 * 5 * 7 * 11 by rfl]
  simp only [hp.dvd_mul]
  intro hd
  rcases hd with (((hd | hd) | hd) | hd) | hd <;>
    have := Nat.le_of_dvd (by decide) hd <;> omega

private theorem charge_bound {p : ℕ} (hp : p.Prime) (h : 24 ≤ p) :
    1 / ((p : ℚ) * p) ≤ (charge p : ℚ) / 100000000 := by
  have hpos : 0 < p := hp.pos
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm (charge p : ℚ)]
  unfold charge
  rw [ite_eq_left (tail_coprime hp h)]
  exact_mod_cast (Nat.lt_mul_div_succ 100000000 (Nat.mul_pos hpos hpos)).le

/-- The tail beyond 3000 contributes at most 1/3000 by the integral test.
This checks the entire finite calculation including that remainder. -/
theorem tail_bound :
    (∑ p ∈ (Icc 24 3000).filter Nat.Prime, 1 / ((p : ℚ) * p)) + 1 / 3000 < t := by
  have hs : (∑ p ∈ (Icc 24 3000).filter Nat.Prime, charge p) ≤ 864609 := by
    rw [← charge_sum]
    exact sum_le_sum_of_subset (filter_subset _ _)
  calc
    _ ≤ (∑ p ∈ (Icc 24 3000).filter Nat.Prime, (charge p : ℚ) / 100000000) + 1 / 3000 := by
      refine add_le_add (sum_le_sum fun p hp ↦ ?_) le_rfl
      obtain ⟨hi, hprime⟩ := mem_filter.mp hp
      exact charge_bound hprime (mem_Icc.mp hi).1
    _ ≤ (864609 : ℚ) / 100000000 + 1 / 3000 := by
      rw [← sum_div]
      gcongr
      exact_mod_cast hs
    _ < t := by norm_num [t]

theorem fifth_power_bound :
    (1 : ℚ) / 7^5 + 1 / (4 * 7^4) < 1 / 1000 := by norm_num

theorem stopping_margin :
    (1 : ℚ) / 3 < 8 / 15 * (899 / 1000 - 11 / 42) := by norm_num

/-- A decreasing reserve pays for the summands in increasing order. -/
private theorem telescope (f F : ℕ → ℚ)
    (hF : ∀ a, 0 < a → 0 ≤ F a)
    (step : ∀ a p, 0 < a → a < p → f p + F p ≤ F a)
    (s : Finset ℕ) (a : ℕ) (ha : 0 < a) (hs : ∀ p ∈ s, a < p) :
    ∑ p ∈ s, f p ≤ F a := by
  induction s using induction_on_min generalizing a with
  | empty => simpa using hF a ha
  | insert p s hp ih =>
    have hap := hs p (mem_insert_self p s)
    rw [sum_insert (fun h ↦ (hp p h).false)]
    exact (add_le_add le_rfl (ih p (ha.trans hap) hp)).trans (step a p ha hap)

/-- Mean bound for any finite set of tail primes, with no upper cutoff. -/
theorem prime_tail (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 24 ≤ p) :
    (∑ p ∈ s, 1 / ((p : ℚ) * p)) < t := by
  rw [← sum_filter_add_sum_filter_not s (· ≤ 3000)]
  refine lt_of_le_of_lt (add_le_add ?_ ?_) tail_bound
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro p hp
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs p h).2, h'⟩, (hs p h).1⟩
  · refine telescope _ (fun a ↦ 1 / a) (fun _ _ ↦ by positivity) ?_ _ 3000
      (by decide) (fun _ h ↦ lt_of_not_ge (mem_filter.mp h).2)
    intro a p ha hap
    have hp := ha.trans hap
    have h : (a : ℚ) + 1 ≤ p := by exact_mod_cast hap
    field_simp
    nlinarith

/-- Union bound for the fifth-power test, even over all integers in the set. -/
theorem fifth_power_tail (s : Finset ℕ) (hs : ∀ p ∈ s, 7 ≤ p) :
    (∑ p ∈ s, 1 / (p : ℚ)^5) < 1 / 1000 := by
  have h : s ⊆ insert 7 (s.erase 7) := by grind
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ by positivity)) ?_
  rw [sum_insert (notMem_erase _ _)]
  refine lt_of_le_of_lt (add_le_add (le_refl _) ?_) fifth_power_bound
  refine telescope _ (fun a ↦ 1 / (4 * (a : ℚ)^4)) (fun _ _ ↦ by positivity) ?_ _ 7
    (by decide) (fun p hp ↦ (hs p (mem_of_mem_erase hp)).lt_of_ne (ne_of_mem_erase hp).symm)
  intro a p ha hap
  have hp := ha.trans hap
  have h₁ : (a : ℚ) + 1 ≤ p := by exact_mod_cast hap
  have h₂ : (a : ℚ) ≤ p := by exact_mod_cast hap.le
  have h₃ : (a : ℚ)^3 * 4 ≤ (p : ℚ)^4 - a^4 := by
    have h₄ : ((a : ℚ) + 1)^4 ≤ (p : ℚ)^4 := by gcongr
    nlinarith [show (0 : ℚ) < a from by positivity]
  have h₅ : (a : ℚ) * (a^3 * 4) ≤ (p : ℚ) * (p^4 - a^4) := by gcongr
  field_simp
  nlinarith

variable {α : Type*}

private theorem swap (s : Finset α) (P : Finset ℕ) (d : α → Finset ℕ)
    (hd : ∀ x ∈ s, d x ⊆ P) (f : α → ℕ → ℚ) :
    (∑ x ∈ s, ∑ p ∈ d x, f x p) = ∑ p ∈ P, ∑ x ∈ s with p ∈ d x, f x p := by
  simp_rw [sum_filter]
  rw [sum_comm (s := P)]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [← sum_filter]
  congr 1
  ext p
  exact (mem_filter.trans (and_iff_right_of_imp fun hp ↦ hd x hx hp)).symm

private theorem moment (s : Finset α) (P : Finset ℕ) (d : α → Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 24 ≤ p) (hd : ∀ x ∈ s, d x ⊆ P)
    (m : ℚ) (hm : 0 ≤ m)
    (h : ∀ p ∈ P, ((s.filter fun x ↦ p ∈ d x).card : ℚ) ≤ m / p) :
    (∑ x ∈ s, ∑ p ∈ d x, 1 / (p : ℚ)) ≤ m * t := by
  rw [swap s P d hd (fun _ p ↦ 1 / p)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prime_tail P hP).le hm)
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  rw [sum_const, nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (h p hp) (by positivity)) ?_
  rw [div_mul_div_comm, mul_one, mul_one_div]

private theorem pairs (s : Finset α) (P : Finset ℕ) (d : α → Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 24 ≤ p) (hd : ∀ x ∈ s, d x ⊆ P)
    (m : ℚ) (hm : 0 ≤ m)
    (h : ∀ p ∈ P, ∀ q ∈ P, q ≠ p →
      ((s.filter fun x ↦ p ∈ d x ∧ q ∈ d x).card : ℚ) ≤ m / p / q) :
    (∑ x ∈ s, ∑ p ∈ d x, (∑ q ∈ (d x).erase p, 1 / (q : ℚ)) * (1 / p)) ≤
      m * t * t := by
  rw [swap s P d hd (fun x p ↦ (∑ q ∈ (d x).erase p, 1 / (q : ℚ)) * (1 / p))]
  have ht : 0 ≤ t := by norm_num [t]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prime_tail P hP).le (mul_nonneg hm ht))
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← sum_mul]
  have hr := moment (s.filter fun x ↦ p ∈ d x) (P.erase p) (fun x ↦ (d x).erase p)
    (fun q hq ↦ hP q (mem_of_mem_erase hq))
    (fun x hx ↦ erase_subset_erase _ (hd x (mem_filter.mp hx).1)) (m / p) (by positivity)
    (by
      intro q hq
      obtain ⟨hne, hq⟩ := mem_erase.mp hq
      simpa [filter_filter, hne] using h p hp q hq hne)
  refine le_trans (mul_le_mul_of_nonneg_right hr (by positivity)) ?_
  apply le_of_eq
  ring

/-- Conditional tail estimate for a fixed head mask. The exceptional set
`s` need only satisfy upper bounds for its cardinality and for the counts
of occurrences of one and two distinct primes. The total mass `m` may be
zero, so masks absent from the sample cause no difficulty. -/
theorem event_bound (s : Finset α) (P : Finset ℕ) (d : α → Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 24 ≤ p) (hd : ∀ x ∈ s, d x ⊆ P)
    (m r : ℚ) (hm : (s.card : ℚ) ≤ m)
    (h₁ : ∀ p ∈ P, ((s.filter fun x ↦ p ∈ d x).card : ℚ) ≤ m / p)
    (h₂ : ∀ p ∈ P, ∀ q ∈ P, q ≠ p →
      ((s.filter fun x ↦ p ∈ d x ∧ q ∈ d x).card : ℚ) ≤ m / p / q)
    (hbad : ∀ x ∈ s, r < ∑ p ∈ d x, 1 / (p : ℚ)) :
    (s.card : ℚ) ≤ m * bound r := by
  have hm' : 0 ≤ m := le_trans (by positivity) hm
  have first : (s.card : ℚ) ≤ m * (if 0 < r then min 1 (t / r) else 1) := by
    split
    · rename_i hr
      rw [mul_min_of_nonneg _ _ hm', mul_one, ← mul_div_assoc]
      refine le_min hm ((le_div_iff₀ hr).mpr ?_)
      rw [← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum fun x hx ↦ (hbad x hx).le).trans (moment s P d hP hd m hm' h₁)
    · simpa using hm
  simp only [bound]
  by_cases hr : 1 / 24 < r
  · rw [ite_eq_left hr, mul_min_of_nonneg _ _ hm', ← mul_div_assoc, ← mul_assoc]
    refine le_min first ((le_div_iff₀ (mul_pos (by linarith) (sub_pos.mpr hr))).mpr ?_)
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun x hx ↦ ?_) (pairs s P d hP hd m hm' h₂)
    have h := hbad x hx
    refine le_trans (mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr hr.le)) ?_
    rw [mul_comm, mul_sum]
    refine sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h₃ : 1 / (p : ℚ) ≤ 1 / 24 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hP p (hd x hx hp)).2)
    have h₄ := add_sum_erase (d x) (fun q ↦ 1 / (q : ℚ)) hp
    linarith
  · rw [ite_eq_right hr]
    exact first

/-- Summing the conditional estimates over the 64 head masks. A sample
can be enlarged with independent trials for primes absent from the modulus.
The hypotheses on `m` count the mass before discarding any good outcomes. -/
theorem exceptional_count (s : Finset α) (P : Finset ℕ) (b d : α → Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 24 ≤ p)
    (hb : ∀ x ∈ s, b x ⊆ head) (hd : ∀ x ∈ s, d x ⊆ P)
    (m : ℚ) (hm : 0 < m)
    (h₀ : ∀ u ∈ head.powerset, ((s.filter fun x ↦ b x = u).card : ℚ) ≤ m * weight u)
    (h₁ : ∀ u ∈ head.powerset, ∀ p ∈ P,
      ((s.filter fun x ↦ b x = u ∧ p ∈ d x).card : ℚ) ≤ m * weight u / p)
    (h₂ : ∀ u ∈ head.powerset, ∀ p ∈ P, ∀ q ∈ P, q ≠ p →
      ((s.filter fun x ↦ b x = u ∧ p ∈ d x ∧ q ∈ d x).card : ℚ) ≤ m * weight u / p / q)
    (hbad : ∀ x ∈ s, 1 / 6 < (∑ p ∈ b x, 1 / (p : ℚ)) + ∑ p ∈ d x, 1 / (p : ℚ)) :
    (s.card : ℚ) < m / 10 := by
  have hmap : Set.MapsTo b (s : Set α) (head.powerset : Set (Finset ℕ)) :=
    fun x hx ↦ mem_powerset.mpr (hb x hx)
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum, ← mul_one_div]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left mask_bound hm)
  rw [mul_sum]
  refine sum_le_sum fun u hu ↦ ?_
  rw [← mul_assoc]
  refine event_bound _ P d hP (fun x hx ↦ hd x (mem_filter.mp hx).1)
    _ _ (h₀ u hu) ?_ ?_ ?_
  · intro p hp
    simpa [filter_filter] using h₁ u hu p hp
  · intro p hp q hq hne
    simpa [filter_filter] using h₂ u hu p hp q hq hne
  · intro x hx
    obtain ⟨h, rfl⟩ := mem_filter.mp hx
    unfold allowance
    linarith [hbad x h]

/-- Each outcome failing the prime-power test has a witness `d x` at least
seven. It suffices to bound the number assigned to each witness. -/
theorem fifth_power_count (s : Finset α) (d : α → ℕ) (hd : ∀ x ∈ s, 7 ≤ d x)
    (m : ℚ) (hm : 0 < m)
    (h : ∀ p ∈ s.image d, ((s.filter fun x ↦ d x = p).card : ℚ) ≤ m / (p : ℚ)^5) :
    (s.card : ℚ) < m / 1000 := by
  have hmap : Set.MapsTo d (s : Set α) (s.image d : Set ℕ) :=
    fun x hx ↦ mem_image_of_mem d hx
  have h' : ∀ p ∈ s.image d, 7 ≤ p := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact hd x hx
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum, ← mul_one_div]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (fifth_power_tail _ h') hm)
  rw [mul_sum]
  exact sum_le_sum fun p hp ↦ by simpa only [mul_one_div] using h p hp

/-- The loss budget in Lemma 2, allowing a bad outcome to be counted twice. -/
theorem eligible_mass {m bad powers good : ℚ}
    (h : m ≤ good + bad + powers) (hb : bad < m / 10) (hp : powers < m / 1000) :
    899 / 1000 * m ≤ good := by linarith

end OddCubes.Tail
