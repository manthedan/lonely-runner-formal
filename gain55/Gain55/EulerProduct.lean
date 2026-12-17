module

public import Gain55.EulerProductVolume
public import Gain55.DivisorComparison

@[expose] public section

/-!
Display (33), the comparison of the selected integers with an Euler product. The finite
expansion runs over the divisors ∏ p^{j_p} with exponents up to a common bound K on the
valuations in S. Its density is at most the product of the full local factors.
-/

open Finset MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55.EulerProduct

variable {E : EulerParams} {a θ : ℕ → ℝ}

/-- Powers of distinct primes that divide k have product dividing k. -/
theorem prod_pow_dvd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (j : ∀ p ∈ P, ℕ) {k : ℕ}
    (h : ∀ y : P, y.1^(j y.1 y.2) ∣ k) : ∏ y ∈ P.attach, y.1^(j y.1 y.2) ∣ k := by
  refine Finset.prod_dvd_of_isRelPrime (fun x _ y _ hxy => ?_) fun y _ => h y
  rw [Function.onFun, ← Nat.coprime_iff_isRelPrime]
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hP _ x.2) (hP _ y.2)).2
    fun e => hxy (Subtype.ext e))

/-- The pointwise divisor expansion at one integer. -/
theorem exp_sum_expo_le (hE : E.Valid a) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hθ : ∀ p ∈ P, 0 ≤ θ p) {k K : ℕ} (hk : 0 < k) (hK : ∀ p, k.factorization p ≤ K)
    {x : ℝ} (hx : 0 < x) :
    Real.exp (∑ p ∈ P, E.expo θ a p (k.factorization p) x) ≤
      ∑ j ∈ P.pi (fun _ => range (K+1)) with ∏ y ∈ P.attach, y.1^(j y.1 y.2) ∣ k,
        ∏ y ∈ P.attach, coeff E θ a y.1 (j y.1 y.2) x := by
  have hloc : ∀ p ∈ P, Real.exp (E.expo θ a p (k.factorization p) x) ≤
      ∑ j ∈ range (K+1), if p^j ∣ k then coeff E θ a p j x else 0 := by
    intro p hp
    refine (exp_expo_le hE (hP p hp) _ x).trans (le_of_eq ?_)
    rw [← sum_filter]
    congr 1
    ext j
    rw [mem_filter, mem_range, mem_range, (hP p hp).pow_dvd_iff_le_factorization hk.ne']
    have := hK p
    omega
  rw [Real.exp_sum]
  refine (prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) hloc).trans ?_
  rw [prod_sum, sum_filter]
  refine sum_le_sum fun j _ => ?_
  have h0 : ∀ y : P, 0 ≤ coeff E θ a y.1 (j y.1 y.2) x := fun y =>
    (coeff_bounds hE (hP _ y.2) (hθ _ y.2) _).1 x hx
  by_cases h : ∀ y : P, y.1^(j y.1 y.2) ∣ k
  · rw [ite_eq_left (prod_pow_dvd hP j h)]
    exact le_of_eq (prod_congr rfl fun y _ => ite_eq_left (h y))
  · push Not at h
    obtain ⟨y,hy⟩ := h
    rw [prod_eq_zero (mem_attach _ y) (ite_eq_right hy)]
    split_ifs
    · exact prod_nonneg fun y _ => h0 y
    · exact le_rfl

/-- The density of the finite expansion is at most the product of the local factors. -/
theorem sum_density_le (hE : E.Valid a) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hθ : ∀ p ∈ P, 0 ≤ θ p) (hsub : E.smallPrimes ⊆ P) (K : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ j ∈ P.pi (fun _ => range (K+1)), (E.spatial x*
        ∏ y ∈ P.attach, coeff E θ a y.1 (j y.1 y.2) x)/(∏ y ∈ P.attach, y.1^(j y.1 y.2) : ℕ) ≤
      (E.spatial x*∏ p ∈ E.smallPrimes, E.smallFactor (θ p) (a p) p x)*
        ∏ p ∈ P with E.Ps < p, E.largeFactor (θ p) (a p) p := by
  have h1 : ∑ j ∈ P.pi (fun _ => range (K+1)), (E.spatial x*
        ∏ y ∈ P.attach, coeff E θ a y.1 (j y.1 y.2) x)/(∏ y ∈ P.attach, y.1^(j y.1 y.2) : ℕ) =
      E.spatial x*∏ p ∈ P, ∑ j ∈ range (K+1), coeff E θ a p j x/(p:ℝ)^j := by
    rw [prod_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [prod_div_distrib, mul_div_assoc]
    push_cast
    rfl
  have h2 : ∏ p ∈ P, factor E θ a p x =
      (∏ p ∈ E.smallPrimes, E.smallFactor (θ p) (a p) p x)*
        ∏ p ∈ P with E.Ps < p, E.largeFactor (θ p) (a p) p := by
    rw [← prod_filter_mul_prod_filter_not P (fun p => p ≤ E.Ps)]
    have e : P.filter (fun p => p ≤ E.Ps) = E.smallPrimes := by
      ext p
      rw [mem_filter, mem_smallPrimes]
      exact ⟨fun h => ⟨hP p h.1,h.2⟩, fun h => ⟨hsub (mem_smallPrimes.2 h),h.2⟩⟩
    rw [e]
    congr 1
    · exact prod_congr rfl fun p hp => ite_eq_left (mem_smallPrimes.1 hp).2
    · refine prod_congr (filter_congr fun p _ => not_le) fun p hp => ite_eq_right ?_
      exact not_le.2 (mem_filter.1 hp).2
  rw [h1, mul_assoc, ← h2]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun p hp => sum_nonneg fun j _ => ?_)
    fun p hp => sum_coeff_le_factor hE (hP p hp) (hθ p hp) _ hx) (spatial_pos E x).le
  exact div_nonneg ((coeff_bounds hE (hP p hp) (hθ p hp) j).1 x hx) (by positivity)

/-- Display (33): the Euler product comparison for a finite set of distinct integers. -/
theorem euler_comparison (hE : E.Valid a) {N : ℝ} (hN : 0 < N) {S P : Finset ℕ} {w : ℕ → ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hsub : E.smallPrimes ⊆ P) (hS : ∀ u ∈ S, 0 < u)
    (hw : ∀ u ∈ S, w u ∈ Set.Icc (0:ℝ) 1) (hs : 0 < selMass N w S)
    (hθ : ∀ p ∈ P, 0 ≤ θ p) :
    selMass N (fun u => w u*(∑ p ∈ P, E.expo θ a p (u.factorization p) (u/N)
        - E.d0*E.L (u/N) - E.T*E.B (u/N))) S ≤
      selMass N w S*Real.log (E.volume θ a/selMass N w S) +
        selMass N w S*∑ p ∈ P with E.Ps < p, Real.log (E.largeFactor (θ p) (a p) p) := by
  have hθs : ∀ p ∈ E.smallPrimes, 0 ≤ θ p := fun p hp => hθ p (hsub hp)
  set K := S.sup id
  have hK : ∀ k ∈ S, ∀ p, k.factorization p ≤ K := fun k hk p =>
    (Nat.factorization_lt p (hS k hk).ne').le.trans (le_sup (f := id) hk)
  have hcoeff : ∀ (j : ∀ p ∈ P, ℕ) (y : P), ∀ x ∈ Set.Ioi (0:ℝ),
      0 ≤ coeff E θ a y.1 (j y.1 y.2) x := fun j y =>
    (coeff_bounds hE (hP _ y.2) (hθ _ y.2) _).1
  have hanti : ∀ j : ∀ p ∈ P, ℕ,
      AntitoneOn (fun x => ∏ y ∈ P.attach, coeff E θ a y.1 (j y.1 y.2) x) (Set.Ioi 0) := fun j =>
    AntitoneOn.finsetProd (fun y _ => (coeff_bounds hE (hP _ y.2) (hθ _ y.2) _).2)
      fun y _ => hcoeff j y
  have hprod : ∀ (j : ∀ p ∈ P, ℕ), ∀ x ∈ Set.Ioi (0:ℝ),
      0 ≤ ∏ y ∈ P.attach, coeff E θ a y.1 (j y.1 y.2) x := fun j x hx =>
    prod_nonneg fun y _ => hcoeff j y x hx
  have hint : ∀ j : ∀ p ∈ P, ℕ, IntegrableOn (fun x =>
      E.spatial x*∏ y ∈ P.attach, coeff E θ a y.1 (j y.1 y.2) x) (Set.Ioi 0) := fun j =>
    integrableOn_spatial_mul hE (hprod j) (hanti j) fun x hx =>
      prod_le_prod₀ (fun y _ => hcoeff j y x hx) fun y _ => coeff_le_one hE (hP _ y.2) _ x
  refine log_comparison_of_divisors (D := P.pi fun _ => range (K+1))
    (d := fun j => ∏ y ∈ P.attach, y.1^(j y.1 y.2))
    (A := fun j x => E.spatial x*∏ y ∈ P.attach, coeff E θ a y.1 (j y.1 y.2) x)
    hN (volume_pos hE hθs) hs (fun p hp => ?_) hw hS
    (fun j _ => prod_pos fun y _ => pow_pos (hP _ y.2).pos _)
    (fun j _ x hx => mul_nonneg (spatial_pos E x).le (hprod j x hx))
    (fun j _ x hx y hy hxy => mul_le_mul (spatial_antitone hE hx hy hxy) (hanti j hx hy hxy)
      (hprod j y hy) (spatial_pos E x).le)
    (fun j _ => hint j) (fun k hk => ?_) ?_
  · have hpP := hP p (mem_filter.1 hp).1
    exact zero_lt_one.trans_le (one_le_largeFactor (gam_pos hE).le hpP
      (hθ p (mem_filter.1 hp).1) (hE.cap_nonneg p hpP) (hE.cap_lt p hpP))
  · rw [← mul_sum, show ∑ p ∈ P, E.expo θ a p (k.factorization p) (k/N)
        - E.d0*E.L (k/N) - E.T*E.B (k/N) = (-E.d0*E.L (k/N) - E.T*E.B (k/N)) +
          ∑ p ∈ P, E.expo θ a p (k.factorization p) (k/N) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (exp_sum_expo_le hE hP hθ (hS k hk) (hK k hk)
      (div_pos (Nat.cast_pos.2 (hS k hk)) hN)) (spatial_pos E _).le
  · unfold EulerParams.volume
    rw [← integral_mul_const]
    refine setIntegral_mono_on (integrable_finsetSum _ fun j _ => (hint j).div_const _)
      ((integrableOn_volume hE hθs).mul_const _) measurableSet_Ioi fun x hx => ?_
    exact sum_density_le hE hP hθ hsub K hx

end LonelyRunner.Gain55.EulerProduct
