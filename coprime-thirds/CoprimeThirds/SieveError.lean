module

public import CoprimeThirds.SieveProgression

/-! # Uniform control of the finite sieve error

Discard at most 2^k small prime factors. Each remaining prime pays
for a factor of two in the k-th root of the original order. -/

@[expose] public section
namespace CoprimeThirds.Sieve
open Finset

theorem error_root (n : ℕ) [NeZero n] {k : ℕ} (hk : 0 < k) :
    (2:ℝ)^#n.primeFactors ≤ 2^(2^k) * (n:ℝ)^(1/(k:ℝ)) := by
  let S := n.primeFactors.filter (2^k ≤ ·)
  have hs : S ⊆ n.primeFactors := filter_subset ..
  have hsmall : #(n.primeFactors \ S) ≤ 2^k := by
    rw [← card_range (2^k)]
    apply card_le_card
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    exact mem_range.mpr (lt_of_not_ge fun h => hp' (mem_filter.mpr ⟨hp,h⟩))
  have hbig : (2^k)^#S ≤ n := by
    rw [← prod_const]
    refine (prod_le_prod (g := fun p : ℕ => p) ?_).trans ?_
    · exact fun p hp => (mem_filter.mp hp).2
    exact Nat.le_of_dvd (NeZero.pos n)
      ((prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans (Nat.prod_primeFactors_dvd _))
  have hbig' : ((2:ℝ)^#S)^k ≤ n := by
    rw [← pow_mul,mul_comm,pow_mul]
    exact_mod_cast hbig
  have hroot : (2:ℝ)^#S ≤ (n:ℝ)^(1/(k:ℝ)) := by
    have hh := Real.rpow_le_rpow (by positivity) hbig' (by positivity : 0 ≤ 1/(k:ℝ))
    rwa [← Real.rpow_natCast_mul (by positivity),mul_one_div_cancel (by positivity : (k:ℝ) ≠ 0),
      Real.rpow_one] at hh
  rw [← card_sdiff_add_card_eq_card hs,pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hsmall) hroot (by positivity) (by positivity)

lemma error (n : ℕ) [NeZero n] {P : Finset ℕ} (hP : #P ≤ #n.primeFactors + 1) :
    (2:ℝ)^#P ≤ 512 * (n:ℝ)^(1/3:ℝ) := by
  refine le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hP) ?_
  rw [pow_succ]
  have hh := error_root n (by decide : 0 < 3)
  norm_num at hh
  linarith only [hh]

lemma mass_anti {P S : Finset ℕ} (hs : S ⊆ P)
    (hp : ∀ p ∈ P, p.Prime) : mass P ≤ mass S := by
  have h0 (p : ℕ) (h : p ∈ P) : 0 ≤ 1-1/(p:ℝ) := by
    have : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))
  unfold mass
  rw [← prod_sdiff hs]
  exact mul_le_of_le_one_left (prod_nonneg fun _ h => h0 _ (hs h))
    (prod_le_one₀ (fun _ h => h0 _ (mem_sdiff.mp h).1) (fun _ _ => sub_le_self _ (by positivity)))

lemma extra_prime {n x p L : ℕ} (hp : p.Prime) :
    weightX n x / 2 ≤ mass ((insert p (n.gcd x).primeFactors).filter (fun q => ¬ q ∣ L)) := by
  have h := weightX_pos n x
  apply le_trans _ (mass_anti (filter_subset ..) (by
    intro q hq
    rcases mem_insert.mp hq with rfl|hh
    · exact hp
    exact Nat.prime_of_mem_primeFactors hh))
  by_cases hm : p ∈ (n.gcd x).primeFactors
  · rw [insert_eq_of_mem hm]
    change _ ≤ weightX n x
    linarith
  rw [mass,prod_insert hm]
  change _ ≤ (1-1/(p:ℝ))*weightX n x
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hdiv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hp'
  linarith only [mul_le_mul_of_nonneg_right hdiv h.le]

end CoprimeThirds.Sieve
