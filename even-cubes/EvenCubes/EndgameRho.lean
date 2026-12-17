module

public import EvenCubes.EndgameTail
public import EvenCubes.IntegralMass
public import EvenCubes.MidpointSieve

/-! # Replacing the midpoint weight by a periodic one -/

@[expose] public section
namespace EvenCubes.Midpoint
open Finset Reciprocal Eligible

variable {n L M m y : ℕ}

lemma good_congr (hM : ∀ p ∈ primes L, p^5 ∣ M) (hL : 23 ≤ L)
    {u v : ℕ} (h : u ≡ v [MOD M]) :
    Reciprocal.good L u ↔ Reciprocal.good L v := by
  have he : hits ((primes L).erase 5) u = hits ((primes L).erase 5) v :=
    filter_congr fun _ hp => h.dvd_iff (prime_dvd hM (mem_of_mem_erase hp))
  have hs : (∀ p ∈ primes L, ¬ p^5 ∣ u) ↔ ∀ p ∈ primes L, ¬ p^5 ∣ v :=
    forall_congr' fun p => forall_congr' fun hp => not_congr (h.dvd_iff (hM _ hp))
  simp only [Reciprocal.good, hs, he, h.dvd_iff (prime_dvd hM (five_mem hL))]

private noncomputable def f (p : ℕ) : ℝ := 1 - 1/p

private lemma factors {p : ℕ} (hp : p.Prime) : 0 ≤ f p ∧ f p ≤ 1 := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  unfold f
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith)),
    sub_le_self _ (by positivity)⟩

private lemma truncated (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (L : ℕ) :
    ∏ p ∈ T with p ≤ L, f p ≤
      (∏ p ∈ T, f p) + ∑ p ∈ T with ¬p ≤ L, 1/(p:ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [forall_mem_insert] at hT
    specialize ih hT.2
    have h0 := (factors hT.1).1
    have h1 := (factors hT.1).2
    rw [filter_insert, filter_insert, prod_insert hp]
    by_cases h : p ≤ L
    · simp only [ite_eq_left h, ite_eq_right (not_not.mpr h),
        prod_insert (show p ∉ T.filter (· ≤ L) from fun e => hp (mem_filter.mp e).1)]
      have hs : 0 ≤ ∑ p ∈ T with ¬p ≤ L, 1/(p:ℝ) := sum_nonneg fun _ _ => by positivity
      nlinarith [mul_le_mul_of_nonneg_left ih h0]
    · simp only [ite_eq_right h, ite_eq_left h,
        sum_insert (show p ∉ T.filter (fun p => ¬p ≤ L) from fun e => hp (mem_filter.mp e).1)]
      have hprod : ∏ p ∈ T, f p ≤ 1 :=
        prod_le_one₀ (fun _ h => (factors (hT.2 _ h)).1) (fun _ h => (factors (hT.2 _ h)).2)
      have e : f p = 1 - 1/p := rfl
      rw [e]
      linarith [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 1/(p:ℝ))]

private lemma short_primes (hyn : y ≤ n) (ho : y % 2 = 1) (h3 : ¬3 ∣ y)
    {p : ℕ} (hp : p ∈ (n.gcd y).primeFactors) : p.Prime ∧ 5 ≤ p ∧ p ≤ n ∧ p ∣ y := by
  obtain ⟨h,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
  have hd := hdiv.trans (Nat.gcd_dvd_right _ _)
  refine ⟨h,?_,(Nat.le_of_dvd (by omega : 0 < y) hd).trans hyn,hd⟩
  have h₂ := h.two_le
  have h₃ := h.eq_two_or_odd'
  rw [Nat.odd_iff] at h₃
  by_contra! hlt
  interval_cases p <;> omega

private lemma rho_approx (hyn : y ≤ n) (ho : y % 2 = 1) (h3 : ¬3 ∣ y)
    (hm : ∀ p ∈ (n.gcd y).primeFactors, p ≤ L → p ∣ m) :
    (∏ p ∈ hits (primes L) m, f p) ≤ rho n y + tailLoss n L y := by
  let T := (n.gcd y).primeFactors
  have hsub : T.filter (· ≤ L) ⊆ hits (primes L) m := by
    intro p hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    obtain ⟨hp',h5,_⟩ := short_primes hyn ho h3 hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h5,hl⟩,hp'⟩,hm p hp hl⟩
  refine le_trans (prod_le_prod_of_subset_of_le_one₀ hsub
    (fun _ h => (factors (prime_spec (mem_filter.mp h).1).1).1)
    (fun _ h _ => (factors (prime_spec (mem_filter.mp h).1).1).2)) ?_
  refine (truncated T (fun _ h => Nat.prime_of_mem_primeFactors h) L).trans (add_le_add le_rfl ?_)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro p hp
  obtain ⟨hp,hl⟩ := mem_filter.mp hp
  obtain ⟨_,_,hn,hd⟩ := short_primes hyn ho h3 hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge hl,hn⟩,hd⟩

private lemma cancel_weight (L m : ℕ) :
    (∏ p ∈ hits (primes L) m, f p) * (invR L m : ℝ) = 1 := by
  unfold invR
  push_cast
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have h : 1 < (p : ℝ) := by exact_mod_cast (prime_spec (mem_filter.mp hp).1).1.one_lt
  unfold f
  field_simp

theorem midpoint_cut (hyn : y ≤ n) (ho : y % 2 = 1) (h3 : ¬3 ∣ y)
    (hm : ∀ p ∈ (n.gcd y).primeFactors, p ≤ L → p ∣ m)
    {C ξ : ℝ} (hξ : 0 < ξ) (ht : tailLoss n L y ≤ ξ)
    (hc : (y : ℝ) * rho n y ≤ C) :
    (y : ℝ) ≤ (C + ξ*n) * (invR L m : ℝ) := by
  have h : (y : ℝ) * (∏ p ∈ hits (primes L) m, f p) ≤ C + ξ*n := by
    refine le_trans (mul_le_mul_of_nonneg_left (rho_approx hyn ho h3 hm) (Nat.cast_nonneg y)) ?_
    rw [mul_add]
    exact add_le_add hc ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg y)).trans
      (by rw [mul_comm]; gcongr))
  have h0 : 1 ≤ (invR L m : ℝ) := by exact_mod_cast invR_ge_one L m
  have h' := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ (invR L m : ℝ))
  rwa [mul_assoc, cancel_weight, mul_one] at h'

end EvenCubes.Midpoint
