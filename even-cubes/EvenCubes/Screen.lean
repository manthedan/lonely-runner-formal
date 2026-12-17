module

public import EvenCubes.Rows
public import EvenCubes.Compare
public import EvenCubes.Reciprocal

/-! # Row moduli for odd totals

For conditional counts the primes of b can be omitted altogether. For
the shared tests take b = 1 and project again to the gcd with n. -/

@[expose] public section
namespace EvenCubes.Screen
open Finset Counts

def primes (L b : ℕ) := (Icc 3 L).filter fun p => p.Prime ∧ ¬p ∣ b
def period (L b : ℕ) := ∏ p ∈ primes L b, p^5

variable {L b p m n t M g : ℕ} {κ : ℝ} {A Z : Finset ℕ}

theorem pos (L b : ℕ) : 0 < period L b :=
  prod_pos fun _ h => pow_pos (mem_filter.mp h).2.1.pos _

instance (L b : ℕ) : NeZero (period L b) := ⟨(pos L b).ne'⟩

theorem odd (L b : ℕ) : Odd (period L b) := by
  apply Nat.coprime_two_left.mp
  apply Nat.Coprime.prod_right
  intro p hp
  obtain ⟨h,hp,_⟩ := mem_filter.mp hp
  exact (Nat.coprime_two_left.mpr (hp.eq_two_or_odd'.resolve_left
    (by have := (mem_Icc.mp h).1; omega))).pow_right _

theorem cop (L b : ℕ) : (period L b).Coprime (2*b) := by
  apply (Nat.coprime_two_right.mpr (odd L b)).mul_right
  apply Nat.Coprime.symm
  apply Nat.Coprime.prod_right
  intro p hp
  obtain ⟨_,h,hb⟩ := mem_filter.mp hp
  exact (h.coprime_iff_not_dvd.mpr hb).symm.pow_right _

theorem supported (hp : p.Prime) (hd : p ∣ period L b) : p ∈ primes L b := by
  by_contra h
  apply hp.coprime_iff_not_dvd.mp _ hd
  apply Nat.Coprime.prod_right
  intro q hq
  apply Nat.Coprime.pow_right
  exact hp.coprime_iff_not_dvd.mpr fun e =>
    h ((Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hq).2.1).mp e ▸ hq)

def Complete (m M L : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ L → p ∣ m → p^5 ∣ M ∧ ¬p^5 ∣ m

theorem Complete.small (h : Complete m M L) (hm : 0 < m) (hκ : 0 < κ) (hL : 1 ≤ κ*L)
    (q : ℕ) (hd : q ∣ m/m.gcd M) (hq : κ*q ≤ 1) : q ≤ 1 := by
  by_contra! hgt
  obtain ⟨p,hp,hpq⟩ := Nat.exists_prime_and_dvd hgt.ne'
  have hpl : p ≤ L := by
    refine (Nat.le_of_dvd (by omega) hpq).trans ?_
    exact_mod_cast (le_of_mul_le_mul_left (hq.trans hL) hκ)
  let g := m.gcd M
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hgp : g*p ∣ m := Nat.mul_dvd_of_dvd_div (Nat.gcd_dvd_left ..) (hpq.trans hd)
  obtain ⟨hM,h5⟩ := h p hp hpl ((dvd_mul_left ..).trans hgp)
  have step : p^(g.factorization p+1) ∣ m := by
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_right ((hp.pow_dvd_iff_le_factorization hg.ne').mpr le_rfl) p).trans hgp
  rcases le_total (g.factorization p+1) 5 with hle|hle
  · exact Nat.pow_succ_factorization_not_dvd hg.ne' hp
      (Nat.dvd_gcd step ((Nat.pow_dvd_pow _ hle).trans hM))
  exact h5 ((Nat.pow_dvd_pow _ hle).trans step)

theorem complete_eligible (ho : Odd m) (hc : m.Coprime b)
    (he : (m : ZMod (period L b)) ∈ eligibleClasses _) : Complete m (period L b) L := by
  have hh := mem_eligibleClasses.mp he
  rw [ZMod.val_natCast,(Eligible.periodic _).map_mod_nat] at hh
  intro p hp hl hd
  have h2 : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ hd)
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hmem : p ∈ primes L b := mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,hl⟩,hp,
    (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd))⟩
  have hM : p^5 ∣ period L b := dvd_prod_of_mem (fun r => r^5) hmem
  have hpM := (dvd_pow_self p (by decide : 5 ≠ 0)).trans hM
  refine ⟨hM,?_⟩
  by_cases h7 : 7 ≤ p
  · exact hh.2.1 p (mem_filter.mpr ⟨hp.mem_primeFactors' hpM,h7,hM⟩)
  have ho' := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left h2)
  have h35 : p ∈ ({3,5} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  exact (hh.1 p (mem_filter.mpr ⟨h35,hpM⟩) hd).elim

/-- The cleaned set may be tested on any modulus containing its small
common prime divisors. -/
def Clean (n m L : ℕ) (Z : Finset ℕ) : Prop :=
  ∀ d : ℕ, (∀ p : ℕ, p.Prime → p ≤ L → p ∣ m → p ∣ n → p ∣ d) →
    testedPairs m d Z = ∅

theorem Complete.tests (hc : Complete m M L) (hz : Clean n m L Z) :
    testedPairs m (m.gcd M) Z = ∅ ∧ testedPairs m ((m.gcd M).gcd n) Z = ∅ := by
  have aux (p : ℕ) (hp : p.Prime) (hl : p ≤ L) (hd : p ∣ m) : p ∣ m.gcd M :=
    Nat.dvd_gcd hd ((dvd_pow_self p (by decide : 5 ≠ 0)).trans (hc p hp hl hd).1)
  exact ⟨hz _ (fun p hp hl hd _ => aux p hp hl hd),
    hz _ (fun p hp hl hd hn => Nat.dvd_gcd (aux p hp hl hd) hn)⟩

end EvenCubes.Screen
