module

public import EvenCubes.IntegralMassCounts

/-! # Integrated mass of the admissible midpoint classes

At a given residue the length of the permitted parameter interval is
exactly `invR`. The finite sum below is therefore the layer-cake integral
in (13), computed without introducing an auxiliary real variable.
-/

@[expose] public section
namespace EvenCubes.Reciprocal
open Finset Eligible

variable {M L x : ℕ}

private lemma ratio_ge_one {p : ℕ} (hp : p ∈ primes L) :
    1 ≤ (p : ℚ) / (p - 1) := by
  have h : 1 < (p : ℚ) := by exact_mod_cast (prime_spec hp).1.one_lt
  rw [one_le_div (by linarith)]
  linarith

theorem invR_ge_one (L x : ℕ) : 1 ≤ invR L x :=
  one_le_prod₀ fun _ hp => ratio_ge_one (mem_filter.mp hp).1

lemma five_lower (hL : 23 ≤ L) (hx : 5 ∣ x) : 5/4 ≤ invR L x := by
  have h : 5 ∈ hits (primes L) x := mem_filter.mpr ⟨five_mem hL,hx⟩
  unfold invR
  rw [← mul_prod_erase _ (fun p : ℕ => (p : ℚ) / (p - 1)) h]
  have h5 : ((5 : ℕ) : ℚ) / (↑(5 : ℕ) - 1) = 5/4 := by norm_num
  rw [h5]
  exact le_mul_of_one_le_right (by norm_num) (one_le_prod₀ fun _ hp =>
    ratio_ge_one (mem_filter.mp (mem_of_mem_erase hp)).1)

lemma integral_total (hL : 23 ≤ L) (hM : ∀ p ∈ primes L, p^5 ∣ M) :
    (∑ x ∈ range M, invR L x) ≤ M * (1115/1000 : ℚ) := by
  have h := weighted_sieve (primes L) (one_dvd M) (by decide) (fun p hp =>
    ⟨(prime_spec hp).1, prime_dvd hM hp, (prime_spec hp).1.not_dvd_one⟩)
  simp at h
  exact h.le.trans (mul_le_mul_of_nonneg_left (euler_bound hL) (by positivity))

private lemma passed_sum (hL : 23 ≤ L) (M : ℕ) :
    ((passed M L false).card : ℚ) + (passed M L true).card * (5/4 : ℚ) ≤
      ∑ x ∈ range M with good L x, invR L x := by
  have hd : Disjoint (passed M L false) (passed M L true) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    simp [passed,trial] at hx hy
    exact hx.2.1 hy.2.1
  have he : ((range M).filter (good L)) = passed M L false ∪ passed M L true := by
    ext x
    simp [passed,trial]
    tauto
  rw [he, sum_union hd]
  refine add_le_add ?_ ?_
  · simpa using (sum_le_sum (s := passed M L false) fun x _ => invR_ge_one L x)
  · rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => five_lower hL ((mem_filter.mp hx).2.1.mpr rfl)

theorem integral_mass [NeZero M] (hL : 23 ≤ L) (hM : ∀ p ∈ primes L, p^5 ∣ M) :
    (∑ x : ZMod M with ¬good L x.val, invR L x.val) < 249/1000 * M := by
  have he : (∑ x : ZMod M with ¬good L x.val, invR L x.val) =
      ∑ x ∈ range M with ¬good L x, invR L x := by
    refine sum_bij' (fun x _ => x.val) (fun x _ => ↑x) ?_ ?_
      (fun x _ => ZMod.natCast_zmod_val x)
      (fun _ h => ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp h).1))
      (fun _ _ => rfl)
    · exact fun x hx => mem_filter.mpr ⟨mem_range.mpr x.val_lt, (mem_filter.mp hx).2⟩
    · intro x hx
      obtain ⟨hx,hg⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _, by rwa [ZMod.val_natCast_of_lt (mem_range.mp hx)]⟩
  rw [he]
  obtain ⟨h0,h1⟩ := passed_lower hL hM
  have h := integral_total hL hM
  rw [← sum_filter_add_sum_filter_not (range M) (good L)] at h
  have hpos : 0 < (M : ℚ) := by exact_mod_cast NeZero.pos M
  linarith [passed_sum hL M]

end EvenCubes.Reciprocal
