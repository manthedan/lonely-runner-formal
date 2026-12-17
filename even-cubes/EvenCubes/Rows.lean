module

public import EvenCubes.Unmarked
public import EvenCubes.Support

/-! # Eligible representatives have few nonunit rows

Only the prime support of a common divisor enters the union bound. No
prime powers are counted here, even when they divide the representative.
-/

public section

namespace EvenCubes

open Finset Eligible Tail

/-- Every nonunit has a prime divisor in common with the modulus. Counting
the multiples of each such prime in one period gives the union bound. -/
theorem nonunitRows_le_mass (g : ℕ) [NeZero g] :
    ((nonunitRows g).card : ℚ) ≤ g * mass g.primeFactors := by
  let T (p : ℕ) := (range g).filter fun u => p ∣ u
  have hsub : #(nonunitRows g) ≤ #(g.primeFactors.biUnion T) := by
    refine card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective g).injOn
    intro u hu
    have h : ¬u.val.Coprime g := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact mem_nonunitRows.mp hu
    obtain ⟨p, hp, hv, hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact mem_biUnion.mpr ⟨p, hp.mem_primeFactors' hg,
      mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), hv⟩⟩
  apply le_trans (Nat.cast_le.mpr (hsub.trans card_biUnion_le))
  rw [Nat.cast_sum, mass, mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro p hp
  rw [mul_one_div]
  simpa [T] using sieve g p ∅ ∅ (Nat.dvd_of_mem_primeFactors hp)
    (Nat.pos_of_mem_primeFactors hp) (by simp)

variable {M g : ℕ}

/-- The first test excludes factors three and five, and oddness excludes two. -/
theorem eligible_coprime [NeZero M] (ho : Odd M) {x : ZMod M} (hx : x ∈ eligibleClasses M)
    (hg : g ∣ M) (hd : g ∣ x.val) : g.Coprime 30 := by
  have hc := basic_iff.mp (mem_eligibleClasses.mp hx).1
  refine (Nat.coprime_two_right.mpr (Odd.of_dvd_nat ho hg)).mul_right (n := 15) ?_
  by_contra h
  obtain ⟨p, hp, hpg, h15⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p, hp, Nat.dvd_gcd (hpg.trans hg) h15, hpg.trans hd⟩) hc

/-- Each prime dividing the common divisor is charged exactly once to a
head or tail test in the reciprocal budget. -/
theorem eligible_mass_bound [NeZero M] (ho : Odd M) {x : ZMod M} (hx : x ∈ eligibleClasses M)
    (hg : g ∣ M) (hd : g ∣ x.val) : mass g.primeFactors ≤ 1 / 6 := by
  let A := hits (head.filter (· ∣ M)) x.val
  let B := hits (large M) x.val
  have hdis : Disjoint A B := by
    refine disjoint_left.mpr fun p ha hb => ?_
    have h₁ := (head_spec (mem_filter.mp (mem_filter.mp ha).1).1).2.2
    have h₂ := (large_spec (mem_filter.mp hb).1).2.2
    omega
  have hsub : g.primeFactors ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hpr, hpg, _⟩ := Nat.mem_primeFactors.mp hp
    have hM := hpg.trans hg
    have hxv := hpg.trans hd
    by_cases h : 24 ≤ p
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨hpr.mem_primeFactors' hM, h⟩, hxv⟩)
    have h7 : 7 ≤ p := by
      have hcop := (eligible_coprime ho hx hg hd).of_dvd_left hpg
      have h2 := hpr.two_le
      by_contra! hlt
      interval_cases p <;> revert hcop <;> decide
    have hhead : p ∈ head := by
      rw [← head_eq]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h7, by omega⟩, hpr⟩
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hhead, hM⟩, hxv⟩)
  calc
    mass g.primeFactors ≤ mass (A ∪ B) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = mass A + mass B := sum_union hdis
    _ ≤ 1 / 6 := (mem_eligibleClasses.mp hx).2.2

/-- The two arithmetic inputs in the odd-order argument for any divisor of both M and x.
The estimate includes the trivial modulus, whose only residue is a unit. -/
theorem eligible_row_bound {M : ℕ} [NeZero M] (ho : Odd M) {x : ZMod M}
    (hx : x ∈ eligibleClasses M) {g : ℕ} [NeZero g] (hg : g ∣ M) (hd : g ∣ x.val) :
    g.Coprime 30 ∧ 6 * (nonunitRows g).card ≤ g := by
  refine ⟨eligible_coprime ho hx hg hd, ?_⟩
  have h := (nonunitRows_le_mass g).trans
    (mul_le_mul_of_nonneg_left (eligible_mass_bound ho hx hg hd) (Nat.cast_nonneg g))
  have h' : (6 : ℚ) * (nonunitRows g).card ≤ g := by linarith
  exact_mod_cast h'

end EvenCubes
