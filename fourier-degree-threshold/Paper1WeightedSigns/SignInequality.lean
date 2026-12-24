module

public import Paper1WeightedSigns.SquareCase
public import Paper1WeightedSigns.Dilation
public import Paper1WeightedSigns.Pattern
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.Polynomial

/-!
# The weighted sign inequality for every nonnegative function (Theorem 1.2)

The groups are indexed by `j : Fin (a + 1)`, group `j` has weight `2 ^ j` and `n j` signs, and
`J = 2 ^ a`. The manuscript removes the groups with fewer than `1 + log₂ (J / j)` signs before
interpolating. Here they stay in: group `j` is interpolated with `N_j = 1024 H_j`, where
`H_j = max (n_j) (1 + a - j)`, which Lemma 3.6 as stated in `Pattern.lean` allows.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open Real MeasureTheory
open scoped BigOperators Polynomial

variable {κ : Type*}

/-! ### Weighted degree of products of one-variable polynomials -/

section Degree

theorem weightedTotalDegree_sum_le {α : Type*} {w : κ → ℕ} {D : ℕ} (s : Finset α)
    {f : α → MvPolynomial κ ℝ} (h : ∀ i ∈ s, (f i).weightedTotalDegree w ≤ D) :
    (∑ i ∈ s, f i).weightedTotalDegree w ≤ D := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨i, hi, him⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  exact (MvPolynomial.le_weightedTotalDegree w him).trans (h i hi)

theorem weightedTotalDegree_C_mul_le (w : κ → ℕ) (c : ℝ) (p : MvPolynomial κ ℝ) :
    (MvPolynomial.C c * p).weightedTotalDegree w ≤ p.weightedTotalDegree w := by
  refine Finset.sup_le fun m hm => MvPolynomial.le_weightedTotalDegree w ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
  exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)

theorem weightedTotalDegree_mul_le (w : κ → ℕ) (p q : MvPolynomial κ ℝ) :
    (p * q).weightedTotalDegree w ≤ p.weightedTotalDegree w + q.weightedTotalDegree w := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
  rw [map_add]
  exact add_le_add (MvPolynomial.le_weightedTotalDegree w h₁)
    (MvPolynomial.le_weightedTotalDegree w h₂)

theorem weightedTotalDegree_one' (w : κ → ℕ) :
    (1 : MvPolynomial κ ℝ).weightedTotalDegree w = 0 := by
  classical
  refine Nat.le_zero.mp (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  have : m = 0 := by
    by_contra h
    exact hm (ite_eq_right h)
  simp [this]

theorem weightedTotalDegree_prod_le {α : Type*} (w : κ → ℕ) (s : Finset α)
    (f : α → MvPolynomial κ ℝ) :
    (∏ i ∈ s, f i).weightedTotalDegree w ≤ ∑ i ∈ s, (f i).weightedTotalDegree w := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, weightedTotalDegree_one']; exact Nat.zero_le _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add_left ih _)

theorem weightedTotalDegree_aeval_X_le (w : κ → ℕ) (j : κ) (q : ℝ[X]) :
    (Polynomial.aeval (MvPolynomial.X j : MvPolynomial κ ℝ) q).weightedTotalDegree w ≤
      w j * q.natDegree := by
  classical
  rw [Polynomial.aeval_eq_sum_range]
  refine weightedTotalDegree_sum_le _ fun i hi => ?_
  rw [MvPolynomial.smul_eq_C_mul]
  refine (weightedTotalDegree_C_mul_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.support_X_pow] at hm
  rw [Finset.mem_singleton.mp hm, Finsupp.weight_single, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem eval_aeval_X (x : κ → ℝ) (j : κ) (q : ℝ[X]) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X j : MvPolynomial κ ℝ) q) =
      q.eval (x j) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add]
  | monomial n c => simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

end Degree

/-! ### The interpolating polynomial -/

variable [Fintype κ] [DecidableEq κ]

/-- The signs of group `j`. -/
def group {n : κ → ℕ} (σ : (Σ j, Fin (n j)) → ℤˣ) (j : κ) : Fin (n j) → ℤˣ := fun i => σ ⟨j, i⟩

/-- `|cube| · G`, where `G(x) = E[F ∏ⱼ Θ_{hⱼ,aⱼ}(xⱼ)]` is the polynomial of (3.11). -/
def interp (n N : κ → ℕ) (F : ((Σ j, Fin (n j)) → ℤˣ) → ℝ) : MvPolynomial κ ℝ :=
  ∑ σ, MvPolynomial.C (F σ) *
    ∏ j, Polynomial.aeval (MvPolynomial.X j) (patternPoly (N j) (n j) (plus (group σ j)))

theorem eval_interp (n N : κ → ℕ) (F : ((Σ j, Fin (n j)) → ℤˣ) → ℝ) (x : κ → ℝ) :
    MvPolynomial.eval x (interp n N F) =
      ∑ σ, F σ * ∏ j, (patternPoly (N j) (n j) (plus (group σ j))).eval (x j) := by
  simp only [interp, map_sum, map_mul, map_prod, MvPolynomial.eval_C, eval_aeval_X]

/-- A sum over the cube of a product over the groups factors. -/
theorem sum_cube_prod {R : Type*} [CommSemiring R] (n : κ → ℕ)
    (f : ∀ j, (Fin (n j) → ℤˣ) → R) :
    ∑ σ : (Σ j, Fin (n j)) → ℤˣ, ∏ j, f j (group σ j) = ∏ j, ∑ τ, f j τ := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Equiv.sum_comp (Equiv.piCurry fun (j : κ) (_ : Fin (n j)) => ℤˣ)
    fun τ => ∏ j, f j (τ j)

/-- The part of `I` in group `j`. -/
def slice {n : κ → ℕ} (I : Finset (Σ j, Fin (n j))) (j : κ) : Finset (Fin (n j)) :=
  Finset.univ.filter fun i => (⟨j, i⟩ : Σ j, Fin (n j)) ∈ I

theorem sigma_slice {n : κ → ℕ} (I : Finset (Σ j, Fin (n j))) :
    Finset.univ.sigma (slice I) = I := by
  ext ⟨j, i⟩; simp [slice]

theorem chi_eq_prod_slice {n : κ → ℕ} (I : Finset (Σ j, Fin (n j)))
    (σ : (Σ j, Fin (n j)) → ℤˣ) : chi I σ = ∏ j, chi (slice I j) (group σ j) := by
  conv_lhs => rw [chi, ← sigma_slice I, Finset.prod_sigma]
  rfl

theorem weight_eq_sum_slice {n : κ → ℕ} (w : κ → ℕ) (I : Finset (Σ j, Fin (n j))) :
    ∑ x ∈ I, w x.1 = ∑ j, w j * (slice I j).card := by
  conv_lhs => rw [← sigma_slice I, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun j _ => (Finset.sum_const (w j)).trans (mul_comm _ _)

/-- **Step 2 of the proof of Theorem 1.2.** Interpolation does not raise the weighted degree. -/
theorem weightedTotalDegree_interp_le {n N : κ → ℕ} (hN : ∀ j, n j ≤ 2 * N j) {w : κ → ℕ} {D : ℕ}
    {F : ((Σ j, Fin (n j)) → ℤˣ) → ℝ} {c : Finset (Σ j, Fin (n j)) → ℝ}
    (hc : ∀ I, c I ≠ 0 → ∑ x ∈ I, w x.1 ≤ D) (hF : ∀ σ, F σ = ∑ I, c I * chi I σ) :
    (interp n N F).weightedTotalDegree w ≤ D := by
  have h : interp n N F = ∑ I, MvPolynomial.C (c I) *
      ∏ j, Polynomial.aeval (MvPolynomial.X j) (∑ τ : Fin (n j) → ℤˣ,
        Polynomial.C (chi (slice I j) τ) *
          patternPoly (N j) (Fintype.card (Fin (n j))) (plus τ)) := by
    have h1 (I : Finset (Σ j, Fin (n j))) := sum_cube_prod n fun j τ =>
      Polynomial.aeval (MvPolynomial.X j : MvPolynomial κ ℝ)
        (Polynomial.C (chi (slice I j) τ) * patternPoly (N j) (Fintype.card (Fin (n j))) (plus τ))
    simp only [map_sum]
    simp only [← h1, Finset.mul_sum]
    rw [Finset.sum_comm, interp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [map_mul, Finset.prod_mul_distrib, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
      ← map_prod, ← chi_eq_prod_slice, Fintype.card_fin]
    simp only [← mul_assoc, ← map_mul]
    rw [← Finset.sum_mul, ← map_sum, ← hF]
  rw [h]
  refine weightedTotalDegree_sum_le _ fun I _ => ?_
  by_cases hI : c I = 0
  · rw [hI, map_zero, zero_mul, MvPolynomial.weightedTotalDegree_zero]
    exact Nat.zero_le _
  · refine (weightedTotalDegree_C_mul_le _ _ _).trans
      ((weightedTotalDegree_prod_le _ _ _).trans (le_trans ?_ (hc I hI)))
    rw [weight_eq_sum_slice]
    refine Finset.sum_le_sum fun j _ => (weightedTotalDegree_aeval_X_le _ _ _).trans ?_
    exact Nat.mul_le_mul_left _ (natDegree_charPattern_le (N j) (by simpa using hN j) _)

/-! ### Integrals over the box -/

omit [DecidableEq κ] in
theorem integral_box_prod (R : κ → ℝ) (g : κ → ℝ → ℝ) :
    ∫ x in box R, ∏ j, g j (x j) = ∏ j, ∫ t in Set.Icc (-R j) (R j), g j t := by
  rw [box, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

/-- `𝔪_j`, the integral of `b_N Θ_{h,a}` over `[-N/2, N/2]`. -/
def mass (N h a : ℕ) : ℝ :=
  ∫ x in Set.Icc (-((N : ℝ) / 2)) ((N : ℝ) / 2), b N x * (patternPoly N h a).eval x

/-- `𝔪'_j`, the integral of `x² b_N Θ_{h,a}` over `[-N/2, N/2]`. -/
def mass₂ (N h a : ℕ) : ℝ :=
  ∫ x in Set.Icc (-((N : ℝ) / 2)) ((N : ℝ) / 2), x ^ 2 * (b N x * (patternPoly N h a).eval x)

theorem density_interp (n N : κ → ℕ) (F : ((Σ j, Fin (n j)) → ℤˣ) → ℝ) (x : κ → ℝ) :
    density (interp n N F) (fun j => b (N j)) x =
      ∑ σ, F σ * ∏ j, (b (N j) (x j) *
        (patternPoly (N j) (n j) (plus (group σ j))).eval (x j)) := by
  rw [density, eval_interp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- **Step 3 of the proof of Theorem 1.2**, the two identities before (3.12). -/
theorem integral_density_interp (n N : κ → ℕ) (F : ((Σ j, Fin (n j)) → ℤˣ) → ℝ) :
    (∫ x in box fun j => (N j : ℝ) / 2, density (interp n N F) (fun j => b (N j)) x =
        ∑ σ, F σ * ∏ j, mass (N j) (n j) (plus (group σ j))) ∧
      ∀ j, ∫ x in box fun j => (N j : ℝ) / 2,
          density (interp n N F) (fun j => b (N j)) x * x j ^ 2 =
        ∑ σ, F σ * (mass₂ (N j) (n j) (plus (group σ j)) *
          ∏ i ∈ Finset.univ.erase j, mass (N i) (n i) (plus (group σ i))) := by
  have hcb (j : κ) := b_continuous (N j)
  have hcp (j : κ) (a : ℕ) : Continuous fun t => (patternPoly (N j) (n j) a).eval t :=
    Polynomial.continuous _
  constructor
  · simp only [density_interp]
    rw [MeasureTheory.integral_finsetSum _ fun σ _ => integrableOn_box
      (Continuous.continuousOn (by fun_prop))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [MeasureTheory.integral_const_mul]
    congr 1
    exact integral_box_prod _ fun j t =>
      b (N j) t * (patternPoly (N j) (n j) (plus (group σ j))).eval t
  · intro j
    simp only [density_interp, Finset.sum_mul]
    rw [MeasureTheory.integral_finsetSum _ fun σ _ => integrableOn_box
      (Continuous.continuousOn (by fun_prop))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [mul_assoc (F σ)]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have h := integral_box_prod (fun j => (N j : ℝ) / 2) fun i t =>
      (if i = j then t ^ 2 else 1) *
        (b (N i) t * (patternPoly (N i) (n i) (plus (group σ i))).eval t)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at h
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
    rw [mass₂]
    refine Eq.trans ?_ (h.trans ?_)
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Finset.prod_mul_distrib]
      ring
    · congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [mass]
      simp only [ite_eq_right (Finset.ne_of_mem_erase hi), one_mul]

/-! ### Products of numbers close to one -/

theorem prod_near_one {α : Type*} (s : Finset α) (m ε : α → ℝ) (h : ∀ i ∈ s, |m i - 1| ≤ ε i)
    (hε : ∑ i ∈ s, ε i ≤ 1 / 2) :
    1 - ∑ i ∈ s, ε i ≤ ∏ i ∈ s, m i ∧ ∏ i ∈ s, m i ≤ 1 + 2 * ∑ i ∈ s, ε i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h0 (i : α) (hi : i ∈ insert a s) : 0 ≤ ε i := (abs_nonneg _).trans (h i hi)
    have hs0 : 0 ≤ ∑ i ∈ s, ε i := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have hma := abs_le.mp (h a (Finset.mem_insert_self a s))
    rw [Finset.sum_insert ha] at hε ⊢
    rw [Finset.prod_insert ha]
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (by linarith)
    set P := ∏ i ∈ s, m i
    set t := ∑ i ∈ s, ε i
    have hP : 0 ≤ P := by linarith
    constructor
    · calc 1 - (ε a + t) ≤ (1 - ε a) * (1 - t) := by nlinarith
        _ ≤ (1 - ε a) * P := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ m a * P := mul_le_mul_of_nonneg_right (by linarith) hP
    · calc m a * P ≤ (1 + ε a) * P := mul_le_mul_of_nonneg_right (by linarith) hP
        _ ≤ (1 + ε a) * (1 + 2 * t) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ ≤ _ := by nlinarith

/-! ### The dyadic scales -/

/-- The size `H_j = max (n_j) (1 + a - j)` used to interpolate group `j`. -/
def groupSize {a : ℕ} (n : Fin (a + 1) → ℕ) (j : Fin (a + 1)) : ℕ := max (n j) (1 + a - j)

theorem one_le_groupSize {a : ℕ} (n : Fin (a + 1) → ℕ) (j : Fin (a + 1)) : 1 ≤ groupSize n j :=
  le_max_of_le_right (by have := j.isLt; omega)

theorem sum_half_pow_le (a : ℕ) :
    ∑ j : Fin (a + 1), ((1 : ℝ) / 2) ^ (1 + a - (j : ℕ)) ≤ 1 := by
  have h (m : ℕ) : ∑ i ∈ Finset.range m, ((1 : ℝ) / 2) ^ (1 + i) = 1 - (1 / 2) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Fin.sum_univ_eq_sum_range (fun j => ((1 : ℝ) / 2) ^ (1 + a - j)) (a + 1),
    ← Finset.sum_range_reflect]
  have : ∑ j ∈ Finset.range (a + 1), ((1 : ℝ) / 2) ^ (1 + a - (a + 1 - 1 - j)) =
      ∑ i ∈ Finset.range (a + 1), ((1 : ℝ) / 2) ^ (1 + i) :=
    Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.mp hj
      congr 1
      omega
  rw [this, h]
  linarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) (a + 1)]

theorem sum_error_le {a : ℕ} (n : Fin (a + 1) → ℕ) :
    ∑ j, ((1 : ℝ) / 2) ^ (25 * groupSize n j) ≤ (1 / 2) ^ 24 := by
  calc _ ≤ ∑ j : Fin (a + 1), ((1 : ℝ) / 2) ^ 24 * (1 / 2) ^ (1 + a - (j : ℕ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← pow_add]
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        have h1 : 1 + a - (j : ℕ) ≤ groupSize n j := le_max_right _ _
        have h2 := one_le_groupSize n j
        omega
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (by positivity) (sum_half_pow_le a)

/-- `∑ⱼ 2ʲ = 2J - 1`. -/
theorem sum_two_pow (a : ℕ) : ∑ j : Fin (a + 1), (2 : ℝ) ^ (j : ℕ) = 2 * 2 ^ a - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ) ^ j) (a + 1)]
  induction a with
  | zero => norm_num
  | succ a ih => rw [Finset.sum_range_succ, ih]; ring

/-- (3.10): `∑ⱼ j (1 + log₂ (J / j)) ≤ 4J`. -/
theorem sum_small_groups_le (a : ℕ) :
    ∑ j : Fin (a + 1), (2 : ℝ) ^ (j : ℕ) * (1 + a - (j : ℕ)) ≤ 4 * 2 ^ a := by
  have h : ∑ j ∈ Finset.range (a + 1), (2 : ℝ) ^ j * (1 + a - j) = 4 * 2 ^ a - a - 3 := by
    induction a with
    | zero => norm_num
    | succ a ih =>
      have h2 := sum_two_pow a
      rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ) ^ j) (a + 1)] at h2
      have h3 : ∑ j ∈ Finset.range (a + 1), (2 : ℝ) ^ j * (1 + ((a + 1 : ℕ) : ℝ) - j) =
          ∑ j ∈ Finset.range (a + 1), (2 : ℝ) ^ j * (1 + a - j) +
            ∑ j ∈ Finset.range (a + 1), (2 : ℝ) ^ j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [Finset.sum_range_succ, h3, ih, h2]
      push_cast
      ring
  rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ) ^ j * (1 + a - j)) (a + 1), h]
  linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]

omit [Fintype κ] [DecidableEq κ] in
theorem S_eq {n : κ → ℕ} (j : κ) (σ : (Σ j, Fin (n j)) → ℤˣ) :
    S n j σ = 2 * plus (group σ j) - n j := by
  have h := sum_sgn_eq (group σ j)
  rw [Fintype.card_fin] at h
  exact h

omit [Fintype κ] [DecidableEq κ] in
theorem abs_S_le {n : κ → ℕ} (j : κ) (σ : (Σ j, Fin (n j)) → ℤˣ) : |S n j σ| ≤ n j := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_sgn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    le_refl]

/-! ### Theorem 1.2 -/

omit [Fintype κ] [DecidableEq κ] in
theorem plus_group_le {n : κ → ℕ} (σ : (Σ j, Fin (n j)) → ℤˣ) (j : κ) :
    plus (group σ j) ≤ n j := by
  simpa using plus_le (group σ j)

/-- The truncated masses are close to `1`, and so is each product of them. -/
theorem prod_mass_near_one {a : ℕ} (n : Fin (a + 1) → ℕ) (σ : (Σ j, Fin (n j)) → ℤˣ)
    (s : Finset (Fin (a + 1))) :
    1 - 1 / 10 ^ 7 ≤ ∏ j ∈ s, mass (1024 * groupSize n j) (n j) (plus (group σ j)) ∧
      ∏ j ∈ s, mass (1024 * groupSize n j) (n j) (plus (group σ j)) ≤ 1 + 2 / 10 ^ 7 := by
  have hδ2 : ((1 : ℝ) / 2) ^ 24 ≤ 1 / 10 ^ 7 := by norm_num
  have hs : ∑ j ∈ s, ((1 : ℝ) / 2) ^ (25 * groupSize n j) ≤ 1 / 10 ^ 7 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => by
      positivity).trans ((sum_error_le n).trans hδ2)
  have hm (j : Fin (a + 1)) : |mass (1024 * groupSize n j) (n j) (plus (group σ j)) - 1| ≤
      (1 / 2) ^ (25 * groupSize n j) :=
    (patternPoly_truncated (one_le_groupSize n j) (le_max_left _ _) (plus_group_le σ j)).1
  obtain ⟨h1, h2⟩ := prod_near_one s _ _ (fun j _ => hm j) (hs.trans (by norm_num))
  constructor <;> linarith

/-- The dilation inequality for the interpolating polynomial, as an inequality between sums over
the cube. -/
theorem dilation_interp {a : ℕ} (n : Fin (a + 1) → ℕ) {D : ℕ}
    {F : ((Σ j, Fin (n j)) → ℤˣ) → ℝ} {c : Finset (Σ j, Fin (n j)) → ℝ}
    (hc : ∀ I, c I ≠ 0 → ∑ x ∈ I, 2 ^ (x.1 : ℕ) ≤ D) (hF : ∀ σ, F σ = ∑ I, c I * chi I σ)
    (hnn : ∀ σ, 0 ≤ F σ) (N : Fin (a + 1) → ℕ) (hN : ∀ j, N j = 1024 * groupSize n j) :
    ∑ j : Fin (a + 1), (2 : ℝ) ^ (j : ℕ) * (1 / ((N j : ℝ) + 1) * ∑ σ, F σ *
        (mass₂ (N j) (n j) (plus (group σ j)) *
          ∏ i ∈ Finset.univ.erase j, mass (N i) (n i) (plus (group σ i)))) ≤
      (D + (2 * 2 ^ a - 1)) * ∑ σ, F σ * ∏ j, mass (N j) (n j) (plus (group σ j)) := by
  have hnH (j) : n j ≤ groupSize n j := le_max_left _ _
  have hn2 (j) : n j ≤ 2 * N j := by
    rw [hN j]
    exact (hnH j).trans (by omega)
  have hdeg : (interp n N F).weightedTotalDegree (fun j : Fin (a + 1) => 2 ^ (j : ℕ)) ≤ D :=
    weightedTotalDegree_interp_le (w := fun j : Fin (a + 1) => 2 ^ (j : ℕ)) hn2 hc hF
  have hinn (x) (hx : x ∈ box fun j => (N j : ℝ) / 2) : 0 ≤ MvPolynomial.eval x (interp n N F) := by
    rw [eval_interp]
    refine Finset.sum_nonneg fun σ _ => mul_nonneg (hnn σ) (Finset.prod_nonneg fun j _ => ?_)
    have hxj := mem_box.mp hx j
    rw [hN j] at hxj ⊢
    exact (patternPoly_pos (one_le_groupSize n j) (hnH j) (plus_group_le σ j) hxj).le
  have hdil := dilation (w := fun j : Fin (a + 1) => 2 ^ (j : ℕ)) (fun j => by positivity)
    (R := fun j => (N j : ℝ) / 2) (c := fun j => 1 / ((N j : ℝ) + 1)) (β := fun j => b (N j)) hdeg
    (fun j => (b_continuous (N j)).continuousOn)
    (fun j x hx => b_pos (by linarith [(Nat.cast_nonneg (N j) : (0 : ℝ) ≤ N j)]))
    (fun j x y hx hy => (b_log_drop hx hy).trans_eq' (by ring)) hinn
  obtain ⟨hI1, hI2⟩ := integral_density_interp n N F
  rw [hI1] at hdil
  simp only [hI2, Nat.cast_pow, Nat.cast_ofNat] at hdil
  rw [sum_two_pow] at hdil
  exact hdil

/-- (3.12): the lower bound for the second moments. -/
theorem second_moment_ge {a : ℕ} (n : Fin (a + 1) → ℕ) (σ : (Σ j, Fin (n j)) → ℤˣ)
    (j : Fin (a + 1)) : (1 - 1 / 10 ^ 7) / 4 * S n j σ ^ 2 ≤
      mass₂ (1024 * groupSize n j) (n j) (plus (group σ j)) *
        ∏ i ∈ Finset.univ.erase j, mass (1024 * groupSize n i) (n i) (plus (group σ i)) := by
  have h1 : S n j σ ^ 2 / 4 ≤ mass₂ (1024 * groupSize n j) (n j) (plus (group σ j)) := by
    rw [S_eq]
    exact (patternPoly_truncated (one_le_groupSize n j) (le_max_left _ _) (plus_group_le σ j)).2
  have h2 := (prod_mass_near_one n σ (Finset.univ.erase j)).1
  have h3 : 0 ≤ S n j σ ^ 2 / 4 := by positivity
  calc _ = S n j σ ^ 2 / 4 * (1 - 1 / 10 ^ 7) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (h3.trans h1)

/-- **Steps 2 to 4 of the proof of Theorem 1.2**, for unnormalized sums over the cube. -/
theorem sum_sign_core {a : ℕ} (n : Fin (a + 1) → ℕ) {D : ℕ}
    {F : ((Σ j, Fin (n j)) → ℤˣ) → ℝ} {c : Finset (Σ j, Fin (n j)) → ℝ}
    (hc : ∀ I, c I ≠ 0 → ∑ x ∈ I, 2 ^ (x.1 : ℕ) ≤ D) (hF : ∀ σ, F σ = ∑ I, c I * chi I σ)
    (hnn : ∀ σ, 0 ≤ F σ) :
    ∑ σ, F σ * ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * (S n j σ ^ 2 / (1024 * groupSize n j + 1)) ≤
      4.001 * (D + (2 * 2 ^ a - 1)) * ∑ σ, F σ := by
  have hdil := dilation_interp n hc hF hnn (fun j => 1024 * groupSize n j) fun _ => rfl
  have hU : ∑ σ, F σ * ∏ j, mass (1024 * groupSize n j) (n j) (plus (group σ j)) ≤
      (1 + 2 / 10 ^ 7) * ∑ σ, F σ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ => (mul_le_mul_of_nonneg_left
      (prod_mass_near_one n σ _).2 (hnn σ)).trans_eq (mul_comm _ _)
  have hlow : (1 - 1 / 10 ^ 7) / 4 * ∑ σ, F σ * ∑ j : Fin (a + 1),
      2 ^ (j : ℕ) * (S n j σ ^ 2 / (1024 * groupSize n j + 1)) ≤
      ∑ j : Fin (a + 1), (2 : ℝ) ^ (j : ℕ) * (1 / (((1024 * groupSize n j : ℕ) : ℝ) + 1) * ∑ σ, F σ *
        (mass₂ (1024 * groupSize n j) (n j) (plus (group σ j)) *
          ∏ i ∈ Finset.univ.erase j,
            mass (1024 * groupSize n i) (n i) (plus (group σ i)))) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ => ?_
    have hNj : ((1024 * groupSize n j : ℕ) : ℝ) = 1024 * groupSize n j := by push_cast; ring
    rw [hNj]
    have h := mul_le_mul_of_nonneg_left (second_moment_ge n σ j) (hnn σ)
    have hpos : 0 ≤ (2 : ℝ) ^ (j : ℕ) * (1 / (1024 * (groupSize n j : ℝ) + 1)) := by positivity
    calc _ = (2 : ℝ) ^ (j : ℕ) * (1 / (1024 * (groupSize n j : ℝ) + 1)) *
          (F σ * ((1 - 1 / 10 ^ 7) / 4 * S n j σ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hpos
      _ = _ := mul_assoc _ _ _
  have hE : 0 ≤ ∑ σ, F σ := Finset.sum_nonneg fun σ _ => hnn σ
  have hW : (0 : ℝ) ≤ D + (2 * 2 ^ a - 1) := by
    have : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ one_le_two
    have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    linarith
  have h1 := hlow.trans (hdil.trans (mul_le_mul_of_nonneg_left hU hW))
  have h2 : 0 ≤ (D + (2 * 2 ^ a - 1)) * ∑ σ, F σ := mul_nonneg hW hE
  generalize ∑ σ, F σ * ∑ j : Fin (a + 1),
      2 ^ (j : ℕ) * (S n j σ ^ 2 / (1024 * (groupSize n j : ℝ) + 1)) = X at h1 ⊢
  generalize ∑ σ, F σ = E at h1 h2 ⊢
  generalize (D : ℝ) + (2 * 2 ^ a - 1) = W at h1 h2 ⊢
  nlinarith

/-- Theorem 1.2 for an integer weighted degree and unnormalized sums. -/
theorem sum_sign_inequality {a : ℕ} (n : Fin (a + 1) → ℕ) {D : ℕ}
    {F : ((Σ j, Fin (n j)) → ℤˣ) → ℝ} {c : Finset (Σ j, Fin (n j)) → ℝ}
    (hc : ∀ I, c I ≠ 0 → ∑ x ∈ I, 2 ^ (x.1 : ℕ) ≤ D) (hF : ∀ σ, F σ = ∑ I, c I * chi I σ)
    (hnn : ∀ σ, 0 ≤ F σ) :
    ∑ σ, F σ * ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ ^ 2 / n j ≤
      (4102 * D + 8208 * 2 ^ a) * ∑ σ, F σ := by
  have hcore := sum_sign_core n hc hF hnn
  have hpt (σ : (Σ j, Fin (n j)) → ℤˣ) :
      ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ ^ 2 / n j ≤
        1025 * ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * (S n j σ ^ 2 / (1024 * groupSize n j + 1)) +
          4 * 2 ^ a := by
    refine le_trans ?_ (add_le_add_right (sum_small_groups_le a) _)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : (j : ℝ) ≤ a := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have hH1 : (1 : ℝ) ≤ groupSize n j := by exact_mod_cast one_le_groupSize n j
    rw [mul_div_assoc, ← mul_assoc, mul_comm 1025, mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total (1 + a - (j : ℕ)) (n j) with h | h
    · have hg : groupSize n j = n j := max_eq_left h
      rw [hg] at hH1 ⊢
      have : S n j σ ^ 2 / n j ≤ 1025 * (S n j σ ^ 2 / (1024 * n j + 1)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [sq_nonneg (S n j σ)]
      linarith
    · have hn : (n j : ℝ) ≤ 1 + a - (j : ℕ) := by
        have h1 : n j + j ≤ 1 + a := by have := j.isLt; omega
        have : (n j : ℝ) + (j : ℕ) ≤ 1 + a := by exact_mod_cast h1
        linarith
      have h1 : S n j σ ^ 2 / n j ≤ n j := by
        refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
        rw [← sq_abs, sq]
        exact mul_le_mul (abs_S_le j σ) (abs_S_le j σ) (abs_nonneg _) (Nat.cast_nonneg _)
      have h2 : 0 ≤ 1025 * (S n j σ ^ 2 / (1024 * groupSize n j + 1)) := by positivity
      linarith
  have hE : 0 ≤ ∑ σ, F σ := Finset.sum_nonneg fun σ _ => hnn σ
  calc _ ≤ ∑ σ, F σ * (1025 * ∑ j : Fin (a + 1),
          2 ^ (j : ℕ) * (S n j σ ^ 2 / (1024 * groupSize n j + 1)) + 4 * 2 ^ a) :=
        Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hnn σ)
    _ = 1025 * ∑ σ, F σ * ∑ j : Fin (a + 1),
          2 ^ (j : ℕ) * (S n j σ ^ 2 / (1024 * groupSize n j + 1)) + 4 * 2 ^ a * ∑ σ, F σ := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
    _ ≤ 1025 * (4.001 * (D + (2 * 2 ^ a - 1)) * ∑ σ, F σ) + 4 * 2 ^ a * ∑ σ, F σ := by gcongr
    _ = (1025 * 4.001 * (D + (2 * 2 ^ a - 1)) + 4 * 2 ^ a) * ∑ σ, F σ := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hE
        have : (0 : ℝ) < 2 ^ a := by positivity
        have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
        linarith

omit [DecidableEq κ] in
/-- Only `0` has negative weighted degree. -/
theorem WeightedDegLE.eq_zero_of_neg {n : κ → ℕ} {w : κ → ℝ} (hw : ∀ j, 0 ≤ w j) {Δ : ℝ}
    (hΔ : Δ < 0) {F : ((Σ j, Fin (n j)) → ℤˣ) → ℝ} (hF : WeightedDegLE n w Δ F) (σ) :
    F σ = 0 := by
  obtain ⟨c, hc, hFc⟩ := hF
  rw [hFc]
  refine Finset.sum_eq_zero fun I _ => ?_
  have : c I = 0 := by
    by_contra h
    have h2 : 0 ≤ ∑ x ∈ I, w x.1 := Finset.sum_nonneg fun x _ => hw x.1
    linarith [hc I h]
  rw [this, zero_mul]

/-- **Theorem 1.2** with the constants that the proof gives: if `F ≥ 0` on the cube has weighted
degree at most `Δ` for the scales `1, 2, 4, …, J = 2ᵃ`, then
`E[F ∑ⱼ j Sⱼ² / nⱼ] ≤ (4102 Δ + 8208 J) E[F]`. Terms with `nⱼ = 0` are zero. -/
theorem weighted_sign_inequality_explicit (a : ℕ) (n : Fin (a + 1) → ℕ) {Δ : ℝ}
    {F : ((Σ j, Fin (n j)) → ℤˣ) → ℝ} (hF : WeightedDegLE n (fun j => 2 ^ (j : ℕ)) Δ F)
    (hnn : ∀ σ, 0 ≤ F σ) :
    𝔼 σ, F σ * ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ ^ 2 / n j ≤
      (4102 * Δ + 8208 * 2 ^ a) * 𝔼 σ, F σ := by
  rcases lt_or_ge Δ 0 with hΔ | hΔ
  · simp [hF.eq_zero_of_neg (fun j => by positivity) hΔ]
  · obtain ⟨c, hc, hFc⟩ := hF
    have h := sum_sign_inequality n (D := ⌊Δ⌋₊) (fun I hI => Nat.le_floor (by
      push_cast; exact hc I hI)) hFc hnn
    have hE : 0 ≤ ∑ σ, F σ := Finset.sum_nonneg fun σ _ => hnn σ
    have h2 := h.trans (mul_le_mul_of_nonneg_right
      (show (4102 * (⌊Δ⌋₊ : ℝ) + 8208 * 2 ^ a) ≤ 4102 * Δ + 8208 * 2 ^ a by
        linarith [Nat.floor_le hΔ]) hE)
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)

/-- **Theorem 1.2 (weighted sign inequality)** with the constant `C₀ = 2^17` of the manuscript: for
every `F ≥ 0` on the cube of weighted degree at most `Δ` for the scales `1, 2, 4, …, J = 2ᵃ`,
`E[F ∑ⱼ j Sⱼ² / nⱼ] ≤ C₀ (Δ + J) E[F]`. -/
theorem weighted_sign_inequality (a : ℕ) (n : Fin (a + 1) → ℕ) {Δ : ℝ}
    {F : ((Σ j, Fin (n j)) → ℤˣ) → ℝ} (hF : WeightedDegLE n (fun j => 2 ^ (j : ℕ)) Δ F)
    (hnn : ∀ σ, 0 ≤ F σ) :
    𝔼 σ, F σ * ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ ^ 2 / n j ≤
      2 ^ 17 * (Δ + 2 ^ a) * 𝔼 σ, F σ := by
  have h := weighted_sign_inequality_explicit a n hF hnn
  rcases lt_or_ge Δ 0 with hΔ | hΔ
  · simp [hF.eq_zero_of_neg (fun j => by positivity) hΔ]
  · refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.expect_nonneg fun σ _ => hnn σ))
    have : (0 : ℝ) < 2 ^ a := by positivity
    linarith

/-- Theorem 1.2 for a polynomial `p` in the signs that is nonnegative on the cube. -/
theorem weighted_sign_inequality_polynomial (a : ℕ) (n : Fin (a + 1) → ℕ) (D : ℕ)
    (p : MvPolynomial (Σ j, Fin (n j)) ℝ)
    (hp : p.weightedTotalDegree (fun x => 2 ^ (x.1 : ℕ)) ≤ D) (hnn : ∀ σ, 0 ≤ cubeEval p σ) :
    𝔼 σ, cubeEval p σ * ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ ^ 2 / n j ≤
      2 ^ 17 * (D + 2 ^ a) * 𝔼 σ, cubeEval p σ := by
  refine weighted_sign_inequality a n (weightedDegLE_of_polynomial (fun j => by positivity)
    fun m hm => ?_) hnn
  have h1 := (MvPolynomial.le_weightedTotalDegree
    (fun x : Σ j, Fin (n j) => 2 ^ (x.1 : ℕ)) hm).trans hp
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
  simp only [smul_eq_mul] at h1
  exact_mod_cast h1

end Paper1Signs
