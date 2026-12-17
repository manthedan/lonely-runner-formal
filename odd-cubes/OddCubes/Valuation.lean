module

public import OddCubes.Eligible

/-! # The bounded modulus and common prime powers in Section 3 -/

@[expose] public section

namespace OddCubes

open Finset Eligible

/-- Keep the prime factors through `L`, with each exponent capped at five. -/
def modulus (n L : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ≤ L), p ^ min (n.factorization p) 5

theorem modulus_pos (n L : ℕ) : 0 < modulus n L := by
  exact prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

theorem modulus_dvd (n L : ℕ) : modulus n L ∣ n := by
  by_cases hn : n = 0
  · rw [hn]
    exact dvd_zero _
  calc
    modulus n L ∣ ∏ p ∈ n.primeFactors.filter (· ≤ L), p ^ n.factorization p :=
      prod_dvd_prod_of_dvd _ _ fun p _ => Nat.pow_dvd_pow p (min_le_left _ _)
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

/-- A common multiple of all the possible moduli for a fixed cutoff. -/
theorem modulus_dvd_factorial_pow (n L : ℕ) : modulus n L ∣ L.factorial ^ 5 := by
  have hfact : L.factorial = ∏ p ∈ Icc 1 L, p := by
    rw [Nat.factorial_eq_prod_range_add_one, ← Nat.Ico_zero_eq_range,
      prod_Ico_add' (fun i : ℕ => i) 0 L 1, zero_add, Ico_add_one_right_eq_Icc]
  rw [hfact, ← prod_pow]
  calc
    modulus n L ∣ ∏ p ∈ n.primeFactors.filter (· ≤ L), p ^ 5 :=
      prod_dvd_prod_of_dvd _ _ fun p _ => Nat.pow_dvd_pow p (min_le_right _ _)
    _ ∣ ∏ p ∈ Icc 1 L, p ^ 5 := by
      apply prod_dvd_prod_of_subset
      intro p hp
      obtain ⟨hp, hL⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, hL⟩

theorem modulus_le (n L : ℕ) : modulus n L ≤ L.factorial ^ 5 :=
  Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _) (modulus_dvd_factorial_pow n L)

variable {n L x p k q : ℕ}

/-- Every relevant prime power up to the cap survives in the modulus. -/
theorem prime_pow_dvd_modulus (hn : n ≠ 0) (hp : p.Prime) (hL : p ≤ L)
    (hk : k ≤ 5) (hd : p ^ k ∣ n) : p ^ k ∣ modulus n L := by
  by_cases hk0 : k = 0
  · simp [hk0]
  have hpn := (dvd_pow_self p hk0).trans hd
  have hmem : p ∈ n.primeFactors.filter (· ≤ L) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, hL⟩
  have hle := (hp.pow_dvd_iff_le_factorization hn).mp hd
  exact (Nat.pow_dvd_pow p (le_min hle hk)).trans
    (dvd_prod_of_mem (fun r => r ^ min (n.factorization r) 5) hmem)

/-- For odd `n`, eligibility rules out every common fifth power. -/
theorem eligible_not_fifth_power (hn : Odd n) (he : eligible (modulus n L) x)
    (hp : p.Prime) : ¬ p ^ 5 ∣ Nat.gcd x (modulus n L) := by
  intro h
  obtain ⟨hx, hM⟩ := Nat.dvd_gcd_iff.mp h
  have hpx := (dvd_pow_self p (by decide : 5 ≠ 0)).trans hx
  have hpM := (dvd_pow_self p (by decide : 5 ≠ 0)).trans hM
  have h2 : p ≠ 2 := fun h => hn.not_two_dvd_nat (h ▸ hpM.trans (modulus_dvd n L))
  by_cases h7 : 7 ≤ p
  · have hm : p ∈ powers (modulus n L) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpM, (modulus_pos n L).ne'⟩, h7, hM⟩
    exact he.2.1 p hm hx
  · have h35 : p ∈ ({3, 5} : Finset ℕ) := by
      have := hp.two_le
      have := hp.eq_two_or_odd
      simp only [mem_insert, mem_singleton]
      omega
    exact he.1 p (mem_filter.mpr ⟨h35, hpM⟩) hpx

/-- At every prime through `L`, the common powers of `x` and `n` are exactly
the common powers of `x` and the bounded modulus. -/
theorem eligible_prime_pow_gcd_iff (hn : Odd n) (he : eligible (modulus n L) x)
    (hp : p.Prime) (hL : p ≤ L) :
    p ^ k ∣ Nat.gcd x (modulus n L) ↔ p ^ k ∣ Nat.gcd x n := by
  constructor
  · exact fun h => h.trans (Nat.gcd_dvd_gcd_of_dvd_right x (modulus_dvd n L))
  · intro h
    obtain ⟨hx, hpn⟩ := Nat.dvd_gcd_iff.mp h
    have hcap := Nat.pow_dvd_pow p (min_le_left k 5)
    have hM := prime_pow_dvd_modulus hn.pos.ne' hp hL (min_le_right k 5) (hcap.trans hpn)
    have hcommon := Nat.dvd_gcd (hcap.trans hx) hM
    rcases le_total k 5 with hle | hle
    · rwa [min_eq_left hle] at hcommon
    · rw [min_eq_right hle] at hcommon
      exact (eligible_not_fifth_power hn he hp hcommon).elim

/-- No prime of a bounded divisor of `(n - x) / g` can still divide `n / g`.
Such a prime would give a further common prime power of `x` and `n`. -/
theorem eligible_coprime_quotient (hn : Odd n) (hx : x < n) (he : eligible (modulus n L) x)
    (hq : q ∣ (n - x) / Nat.gcd x (modulus n L)) (hqL : q ≤ L) :
    Nat.Coprime (n / Nat.gcd x (modulus n L)) q := by
  let g := Nat.gcd x (modulus n L)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x (modulus_pos n L)
  have hgn : g ∣ n := (Nat.gcd_dvd_right _ _).trans (modulus_dvd n L)
  have hgm : g ∣ n - x := Nat.dvd_sub hgn (Nat.gcd_dvd_left _ _)
  have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hq
    (Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hx) hgm) hg)
  apply Nat.coprime_of_dvd
  intro p hp hpn hpq
  have hpL := (Nat.le_of_dvd hqpos hpq).trans hqL
  have hgnp : g * p ∣ n := Nat.mul_dvd_of_dvd_div hgn hpn
  have hgmp : g * p ∣ n - x := Nat.mul_dvd_of_dvd_div hgm (hpq.trans hq)
  have hgxp : g * p ∣ x := (Nat.dvd_sub_iff_right hx.le hgnp).mp hgmp
  have hstep : p ^ (g.factorization p + 1) ∣ g * p := by
    rw [pow_succ]
    exact Nat.mul_dvd_mul_right ((hp.pow_dvd_iff_le_factorization hg.ne').mpr le_rfl) p
  exact Nat.pow_succ_factorization_not_dvd hg.ne' hp
    ((eligible_prime_pow_gcd_iff hn he hp hpL).mpr (hstep.trans (Nat.dvd_gcd hgxp hgnp)))

/-- Equation (2) of Section 3, together with its consequence for the refined
residue classes in Section 4. -/
theorem eligible_gcd_mul (hn : Odd n) (hx : x < n) (he : eligible (modulus n L) x)
    (hq : q ∣ (n - x) / Nat.gcd x (modulus n L)) (hqL : q ≤ L) :
    let g := Nat.gcd x (modulus n L)
    Nat.gcd n (g * q) = g ∧ Nat.gcd (modulus n L) (g * q) = g := by
  let g := Nat.gcd x (modulus n L)
  have hgM : g ∣ modulus n L := Nat.gcd_dvd_right _ _
  have hgn := hgM.trans (modulus_dvd n L)
  have hcop : Nat.gcd (n / g) q = 1 := eligible_coprime_quotient hn hx he hq hqL
  have heq : Nat.gcd n (g * q) = g := by
    calc
      _ = Nat.gcd (g * (n / g)) (g * q) := by rw [Nat.mul_div_cancel' hgn]
      _ = g := by rw [Nat.gcd_mul_left, hcop, mul_one]
  refine ⟨heq, Nat.dvd_antisymm ?_ (Nat.dvd_gcd hgM (dvd_mul_right _ _))⟩
  exact (Nat.gcd_dvd_gcd_of_dvd_left (g * q) (modulus_dvd n L)).trans (dvd_of_eq heq)

end OddCubes
