module

public import Paper1WeightedSigns.ProductDensity
public import Paper1WeightedSigns.Torus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic

/-!
# The generating polynomial and its continuation (Section 4.3, Lemmas 4.4 to 4.6)

`gen f z` is the generating polynomial `𝒢_f(z)`. On the box `|z_j| ≤ η = 1/100` its logarithmic
derivative is controlled by Lemma 4.3. The point `z = (-2^j t)_j` with large `t` is reached by
`z_j cosh(2^j u) = -2^j t`: as a function of `x = cos θ`, `𝒢_f((z_j cos(2^j θ))_j)` is a polynomial
of degree at most `2d`, and `θ = iu` corresponds to `x = cosh u ≥ 1`. The growth of a polynomial
outside `[-1, 1]` is bounded by Chebyshev's inequality in place of the maximum principle.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open Finset
open scoped BigOperators Polynomial

/-! ### Two elementary facts -/

/-- **Lemma 4.5**: a polynomial of degree at most `D` that is bounded by `B` on `[-1, 1]` is bounded
by `e^{Du} B` at `cosh u = cos(iu)`. -/
theorem growth {Q : ℝ[X]} {D : ℕ} (hQ : Q.natDegree ≤ D) {B : ℝ}
    (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ B) {u : ℝ} (hu : 0 ≤ u) :
    |Q.eval (Real.cosh u)| ≤ Real.exp (D * u) * B := by
  have key {R : ℝ[X]} (hR : R.natDegree ≤ D) {b : ℝ} (hb : 0 < b)
      (hRb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |R.eval x| ≤ b) :
      R.eval (Real.cosh u) ≤ Real.exp (D * u) * b := by
    have h := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (n := D)
      (P := Polynomial.C b⁻¹ * R) (k := 0) (Real.one_le_cosh u)
      (Polynomial.degree_le_of_natDegree_le ((Polynomial.natDegree_C_mul_le _ _).trans hR))
      fun x hx => by
        rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos (inv_pos.mpr hb),
          inv_mul_le_one₀ hb]
        exact hRb x hx
    simp only [Function.iterate_zero, id_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.Chebyshev.T_real_cosh, Int.cast_natCast] at h
    have h2 : Real.cosh (D * u) ≤ Real.exp (D * u) := by
      have h3 : Real.exp (-(D * u)) ≤ Real.exp (D * u) :=
        Real.exp_le_exp.mpr (by have : 0 ≤ D * u := by positivity
                                linarith)
      rw [Real.cosh_eq]; linarith
    rw [inv_mul_le_iff₀ hb] at h
    exact h.trans (by rw [mul_comm]; gcongr)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by norm_num))
  have he := Real.exp_pos (D * u)
  have hb : 0 < B + ε / Real.exp (D * u) := by positivity
  have hle : B ≤ B + ε / Real.exp (D * u) := by
    have : 0 < ε / Real.exp (D * u) := by positivity
    linarith
  have heq : Real.exp (D * u) * (B + ε / Real.exp (D * u)) = Real.exp (D * u) * B + ε := by
    field_simp
  rw [← heq, abs_le']
  refine ⟨key hQ hb fun x hx => (hB x hx).trans hle, ?_⟩
  have := key (R := -Q) (by rwa [Polynomial.natDegree_neg]) hb fun x hx => by
    rw [Polynomial.eval_neg, abs_neg]; exact (hB x hx).trans hle
  rwa [Polynomial.eval_neg] at this

/-- Integrating a bound for the logarithmic derivative over `[0, 1]`. -/
theorem exp_bounds {h h' : ℝ → ℝ} {B : ℝ} (hd : ∀ y, HasDerivAt h (h' y) y)
    (hb : ∀ y ∈ Set.Icc (0 : ℝ) 1, |h' y| ≤ B * h y) :
    h 0 * Real.exp (-B) ≤ h 1 ∧ h 1 ≤ h 0 * Real.exp B := by
  have hder (s : ℝ) (y : ℝ) : HasDerivAt (fun y => h y * Real.exp (s * y))
      ((h' y + s * h y) * Real.exp (s * y)) y := by
    have h1 : HasDerivAt (fun y => Real.exp (s * y)) (Real.exp (s * y) * s) y :=
      (by simpa using (hasDerivAt_id y).const_mul s : HasDerivAt (fun y => s * y) s y).exp
    exact ((hd y).mul h1).congr_deriv (by ring)
  have hcont (s : ℝ) : ContinuousOn (fun y => h y * Real.exp (s * y)) (Set.Icc 0 1) :=
    fun y _ => (hder s y).continuousAt.continuousWithinAt
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  constructor
  · have hm : MonotoneOn (fun y => h y * Real.exp (B * y)) (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont B)
        (fun y _ => (hder B y).differentiableAt.differentiableWithinAt) fun y hy => by
          rw [(hder B y).deriv]
          have := hb y (interior_subset hy)
          rw [abs_le] at this
          exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have := hm h0 h1 zero_le_one
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    calc _ ≤ h 1 * Real.exp B * Real.exp (-B) := by gcongr
      _ = h 1 := by rw [mul_assoc, ← Real.exp_add]; simp
  · have hm : AntitoneOn (fun y => h y * Real.exp (-B * y)) (Set.Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcont (-B))
        (fun y _ => (hder (-B) y).differentiableAt.differentiableWithinAt) fun y hy => by
          rw [(hder (-B) y).deriv]
          have := hb y (interior_subset hy)
          rw [abs_le] at this
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have := hm h0 h1 zero_le_one
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    calc h 1 = h 1 * Real.exp (-B) * Real.exp B := by rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := by gcongr

/-! ### The generating polynomial -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N d a : ℕ} {T : Finset (ι → ℤ)}
  {c : (ι → ℤ) → ℂ} {f : (ι → Fin N) → ℝ}

/-- (4.11): `𝒢_f(z) = ∫ f(x) ∏_i (1 + ∑_j z_j g_j(x_i)) dx`. -/
def gen (f : (ι → Fin N) → ℝ) (z : Fin (a + 1) → ℝ) : ℝ :=
  pair f fun _ u => (1 + ∑ j, z j * gker j ((u : ℕ) / N)) / N

/-- `x ↦ 𝒢_f((z_j T_{2^j}(x))_j)` as a polynomial; at `x = cos θ` its value is
`𝒢_f((z_j cos(2^j θ))_j)`. -/
def genPoly (f : (ι → Fin N) → ℝ) (z : Fin (a + 1) → ℝ) : ℝ[X] :=
  ∑ x, Polynomial.C (f x) * ∏ i, (Polynomial.C (1 / N : ℝ) + ∑ j : Fin (a + 1),
    Polynomial.C (z j * gker j ((x i : ℕ) / N) / N) * Polynomial.Chebyshev.T ℝ (2 ^ (j : ℕ) : ℕ))

theorem eval_genPoly (f : (ι → Fin N) → ℝ) (z : Fin (a + 1) → ℝ) (x : ℝ) :
    (genPoly f z).eval x =
      gen f fun j => z j * (Polynomial.Chebyshev.T ℝ (2 ^ (j : ℕ) : ℕ)).eval x := by
  simp only [genPoly, gen, pair, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add]
  refine sum_congr rfl fun y _ => ?_
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [add_div, sum_div]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- **Lemma 4.4 (i)**: `𝒢_f` has weighted degree at most `2d`, in the form that is used, namely
`𝒢_f((z_j cos(2^j θ))_j)` is a polynomial of degree at most `2d` in `cos θ`. -/
theorem natDegree_genPoly_le (h : GridTrig d T c f) (hN : 8 * 2 ^ a ≤ N) (z : Fin (a + 1) → ℝ) :
    (genPoly f z).natDegree ≤ 2 * d := by
  classical
  let H : Option (Fin (a + 1)) → Fin N → ℝ := fun o u =>
    o.elim (1 / N : ℝ) fun j => z j / N * gker j ((u : ℕ) / N - 0)
  let Tp : Option (Fin (a + 1)) → ℝ[X] := fun o =>
    o.elim 1 fun j => Polynomial.Chebyshev.T ℝ (2 ^ (j : ℕ) : ℕ)
  have hexp : genPoly f z =
      ∑ τ : ι → Option (Fin (a + 1)), Polynomial.C (pair f fun i => H (τ i)) * ∏ i, Tp (τ i) := by
    have h1 (x : ι → Fin N) : ∏ i, (Polynomial.C (1 / N : ℝ) + ∑ j : Fin (a + 1),
        Polynomial.C (z j * gker j ((x i : ℕ) / N) / N) *
          Polynomial.Chebyshev.T ℝ (2 ^ (j : ℕ) : ℕ)) =
        ∑ τ : ι → Option (Fin (a + 1)), Polynomial.C (∏ i, H (τ i) (x i)) * ∏ i, Tp (τ i) := by
      have h2 (i : ι) : (Polynomial.C (1 / N : ℝ) + ∑ j : Fin (a + 1),
          Polynomial.C (z j * gker j ((x i : ℕ) / N) / N) *
            Polynomial.Chebyshev.T ℝ (2 ^ (j : ℕ) : ℕ)) =
          ∑ o, Polynomial.C (H o (x i)) * Tp o := by
        rw [Fintype.sum_option]
        simp only [H, Tp, Option.elim_none, Option.elim_some, mul_one, sub_zero]
        congr 1
        exact sum_congr rfl fun j _ => by congr 2; ring
      simp only [h2]
      rw [prod_univ_sum, Fintype.piFinset_univ]
      exact sum_congr rfl fun τ _ => by rw [prod_mul_distrib, map_prod]
    simp only [genPoly, h1, mul_sum, pair, map_sum, map_mul, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun τ _ => sum_congr rfl fun x _ => by ring
  rw [hexp]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun τ _ => ?_
  by_cases h0 : (pair f fun i => H (τ i)) = 0
  · rw [h0, Polynomial.C_0, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le _
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have h1 := h.weight_le hN (univ.filter fun i => τ i ≠ none) (fun i => (τ i).getD 0) _
    (fun i hi => ?_) h0
  · have h2 : ∑ i, (Tp (τ i)).natDegree =
        ∑ i with τ i ≠ none, 2 ^ (((τ i).getD 0 : Fin (a + 1)) : ℕ) := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      cases hi : τ i with
      | none => simp [Tp]
      | some j => simp [Tp, Polynomial.Chebyshev.natDegree_T, Int.natAbs_pow]
    rw [h2]
    exact_mod_cast h1
  · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hi).2
    exact ⟨z j / N, 0, by simp [hj, H]⟩

theorem gen_zero (f : (ι → Fin N) → ℝ) :
    gen f (0 : Fin (a + 1) → ℝ) = pair f fun _ _ => 1 / N := by simp [gen]

/-- **Lemma 4.4 (iii)** with `C₃ = 44316002` and `η = 1/100`. -/
theorem gen_bounds (h : GridTrig d T c f) (hf : ∀ x, 0 ≤ f x) (hN : 8 * 2 ^ a ≤ N)
    (hd : 2 ^ a ≤ 2 * d) (hd' : d ≤ 2 ^ a) {m : ℝ} (hcard : (Fintype.card ι : ℝ) ≤ m)
    (hm : (d : ℝ) * (a + 1) ≤ m) {t : ℝ} (ht : 0 ≤ t) {z : Fin (a + 1) → ℝ}
    (hz : ∀ j, |z j| ≤ 1 / 100) (hzt : ∀ j, |z j| ≤ 2 ^ (j : ℕ) * t) :
    gen f (0 : Fin (a + 1) → ℝ) * Real.exp (-(44316002 * √(m * (d * (a + 1))) * t)) ≤ gen f z ∧
      gen f z ≤ gen f (0 : Fin (a + 1) → ℝ) * Real.exp (44316002 * √(m * (d * (a + 1))) * t) := by
  have hN0 : 0 < N := by have : 0 < 2 ^ a := by positivity
                         omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set κ : ℝ := √(m * (d * (a + 1))) with hκ
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  have hκ2 : κ ^ 2 = m * (d * (a + 1)) := Real.sq_sqrt (by positivity)
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  let s : Fin N → ℝ := fun u => ∑ j, z j * gker j ((u : ℕ) / N)
  have hs (u) : |s u| ≤ 49 / 100 := by
    calc |s u| ≤ ∑ j, |z j * gker j ((u : ℕ) / N)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (a + 1), 1 / 100 * |gker j ((u : ℕ) / N)| := sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hz j) (abs_nonneg _)
      _ ≤ _ := by
          rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => |gker j ((u : ℕ) / N)|)]
          have := sum_abs_gker_le a ((u : ℕ) / N)
          linarith
  let P : ℝ → ι → Fin N → ℝ := fun y _ u => (1 + y * s u) / N
  have hP (y) (hy : y ∈ Set.Icc (0 : ℝ) 1) (i u) : 1 / 2 / N ≤ P y i u := by
    refine div_le_div_of_nonneg_right ?_ hNr.le
    have h1 : |y * s u| ≤ 49 / 100 := by
      rw [abs_mul, abs_of_nonneg hy.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hy.2).trans (hs u)
    have := (abs_le.mp h1).1
    linarith
  have hder (y : ℝ) : HasDerivAt (fun y => pair f (P y))
      (∑ i, pair f (Function.update (P y) i fun u => s u / N)) y := by
    have h1 (i : ι) (x : ι → Fin N) : HasDerivAt (fun y => P y i (x i)) (s (x i) / N) y := by
      have : HasDerivAt (fun y : ℝ => 1 + y * s (x i)) (s (x i)) y := by
        simpa using ((hasDerivAt_id y).mul_const (s (x i))).const_add 1
      exact this.div_const _
    have h2 : HasDerivAt (fun y => ∑ x, f x * ∏ i, P y i (x i))
        (∑ x, f x * ∑ i, (∏ l ∈ univ.erase i, P y l (x l)) • (s (x i) / N)) y :=
      HasDerivAt.fun_sum fun x _ => (HasDerivAt.fun_finsetProd fun i _ => h1 i x).const_mul _
    refine h2.congr_deriv ?_
    simp only [pair_update, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by rw [smul_eq_mul]; ring
  have hbd (y) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      |∑ i, pair f (Function.update (P y) i fun u => s u / N)| ≤
        44316002 * κ * t * pair f (P y) := by
    have hZ : 0 ≤ pair f (P y) :=
      pair_nonneg hf fun i u => le_trans (by positivity) (hP y hy i u)
    let α : Fin (a + 1) → ℝ := fun j => z j / (2 ^ (j : ℕ) * t)
    have hα (j) : |α j| ≤ 1 := by
      simp only [α]
      rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 ^ (j : ℕ) * t)]
      exact div_le_one_of_le₀ (hzt j) (by positivity)
    have hzα (j) : z j = t * (2 ^ (j : ℕ) * α j) := by
      rcases ht.eq_or_lt with rfl | ht
      · have := hzt j
        simp only [mul_zero, abs_nonpos_iff] at this
        simp [this]
      · simp only [α]; field_simp
    have hT := tilt_bound_bootstrap h hf hN hd hd' hcard hm (hP y hy) (α := fun _ => α)
      (fun _ => hα) fun _ => 0
    have heq : ∑ i, pair f (Function.update (P y) i fun u => s u / N) =
        t * ∑ i, ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * (α j *
          pair f (Function.update (P y) i fun u => gker j ((u : ℕ) / N - 0) / N)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have h1 : (fun u => s u / N) = fun u : Fin N => ∑ j : Fin (a + 1),
          z j * (gker j ((u : ℕ) / N - 0) / N) := by
        funext u
        simp only [s, sum_div, sub_zero]
        exact sum_congr rfl fun j _ => by ring
      rw [h1, pair_update_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [pair_update_smul]
      nth_rewrite 1 [hzα j]
      ring
    rw [heq]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    calc _ ≤ t ^ 2 * (44316000 * 44316004 * (m * (d * (a + 1))) * pair f (P y) ^ 2) := by gcongr
      _ = 44316000 * 44316004 * (t ^ 2 * κ ^ 2 * pair f (P y) ^ 2) := by rw [hκ2]; ring
      _ ≤ 44316002 ^ 2 * (t ^ 2 * κ ^ 2 * pair f (P y) ^ 2) := by gcongr; norm_num
      _ = _ := by ring
  have hfin := exp_bounds hder hbd
  have h0 : pair f (P 0) = gen f (0 : Fin (a + 1) → ℝ) := by rw [gen_zero]; simp [P]
  have h1 : pair f (P 1) = gen f z := by simp [P, gen, s]
  rwa [h0, h1] at hfin

/-! ### The polynomial `Ψ_f` -/

/-- `Ψ_f(t) = ∑_n f̂(n) (-t)^{|supp n|}` as a real polynomial, for the coefficients `c`. -/
def psiPoly (T : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) : ℝ[X] :=
  ∑ n ∈ T, Polynomial.C (c n).re * (-Polynomial.X) ^ suppCard n

omit [DecidableEq ι] in
theorem eval_psiPoly (T : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (t : ℝ) :
    (psiPoly T c).eval t = ∑ n ∈ T, (c n).re * (-t) ^ suppCard n := by
  simp [psiPoly, Polynomial.eval_finsetSum]

omit [DecidableEq ι] in
theorem natDegree_psiPoly_le (h : GridTrig d T c f) : (psiPoly T c).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
  rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
  exact (suppCard_le n).trans (h.degree n hn)

/-- **Lemma 4.4 (ii)**: `𝒢_f((-2^j t)_j) = Ψ_f(t)`. -/
theorem gen_eq_psi (h : GridTrig d T c f) (hN : 8 * 2 ^ a ≤ N) (hd : d ≤ 2 ^ a) (t : ℝ) :
    gen f (fun j : Fin (a + 1) => -(2 ^ (j : ℕ) * t)) = (psiPoly T c).eval t := by
  have hN0 : 0 < N := by have : 0 < 2 ^ a := by positivity
                         omega
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have h1 (u : Fin N) : 1 + ∑ j : Fin (a + 1), -(2 ^ (j : ℕ) * t) * gker j ((u : ℕ) / N) =
      1 + t - t * dyK (2 ^ a) ((u : ℕ) / N) := by
    have := sum_mul_gker a ((u : ℕ) / N)
    rw [← Fin.sum_univ_eq_sum_range (fun j => 2 ^ j * gker j ((u : ℕ) / N))] at this
    have h2 : ∑ j : Fin (a + 1), -(2 ^ (j : ℕ) * t) * gker j ((u : ℕ) / N) =
        -t * ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * gker j ((u : ℕ) / N) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [h2, this]; ring
  have h2 : (gen f (fun j : Fin (a + 1) => -(2 ^ (j : ℕ) * t)) : ℂ) =
      ∑ n ∈ T, c n * (((-t) ^ suppCard n : ℝ) : ℂ) := by
    simp only [gen, h1]
    rw [h.pair_eq]
    refine sum_congr rfl fun n hn => ?_
    congr 1
    have h3 (i : ι) : ∑ u : Fin N, ec (n i * ((u : ℕ) / N : ℝ)) *
        (((1 + t - t * dyK (2 ^ a) ((u : ℕ) / N)) / N : ℝ) : ℂ) =
        if n i ≠ 0 then ((-t : ℝ) : ℂ) else 1 := by
      have h4 := sum_ec_mul_dyK (n := 2 ^ a) (by positivity) (k := n i) (by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast (natAbs_le_degree h hn i).trans hd) hN 0
      have h5 := sum_ec_grid hN0 (n i)
      have h6 : (N : ℤ) ∣ n i ↔ n i = 0 := by
        refine ⟨fun hdvd => Int.eq_zero_of_abs_lt_dvd hdvd ?_, fun h0 => h0 ▸ dvd_zero _⟩
        have := natAbs_le_degree h hn i
        have h7 : 0 < 2 ^ a := by positivity
        rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : (n i).natAbs < N)
      simp only [sub_zero, mul_zero, ec_zero, mul_one] at h4
      have h7 : ∑ u : Fin N, ec (n i * ((u : ℕ) / N : ℝ)) *
          (((1 + t - t * dyK (2 ^ a) ((u : ℕ) / N)) / N : ℝ) : ℂ) =
          ((1 + t : ℂ) * ∑ u : Fin N, ec (n i * ((u : ℕ) / N : ℝ)) -
            t * ∑ u : Fin N, ec (n i * ((u : ℕ) / N : ℝ)) *
              (dyK (2 ^ a) ((u : ℕ) / N) : ℂ)) / N := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_div]
        exact sum_congr rfl fun u _ => by push_cast; ring
      rw [h7, h4, h5]
      by_cases h0 : n i = 0
      · simp only [h0, dvd_zero, ite_true, ne_eq, not_true_eq_false, ite_false]
        field_simp; ring
      · rw [ite_eq_right (fun h => h0 (h6.mp h)), ite_eq_left h0]
        push_cast; field_simp; ring
    simp only [h3]
    rw [← prod_filter, prod_const, suppCard]
    push_cast; rfl
  have h3 := congrArg Complex.re h2
  rw [Complex.ofReal_re, Complex.re_sum] at h3
  rw [h3, eval_psiPoly]
  exact sum_congr rfl fun n _ => by rw [Complex.re_mul_ofReal]

theorem gen_zero_eq_psi (h : GridTrig d T c f) (hN : 8 * 2 ^ a ≤ N) (hd : d ≤ 2 ^ a) :
    gen f (0 : Fin (a + 1) → ℝ) = (psiPoly T c).eval 0 := by
  rw [← gen_eq_psi h hN hd]; congr 1; funext j; simp

theorem le_cosh_self {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.cosh x := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 := Real.exp_pos (-x)
  rw [Real.cosh_eq]
  nlinarith [sq_nonneg (x - 1)]

/-- **Lemma 4.6, first bound** (4.12) with `C₄ = 44316202`: the single-scale continuation
`z_j = -2^j t / cosh(2^j u)`, `u = 100 t`, to the imaginary angle `iu`. -/
theorem abs_psi_le (h : GridTrig d T c f) (hf : ∀ x, 0 ≤ f x) (hN : 8 * 2 ^ a ≤ N)
    (hd : 2 ^ a ≤ 2 * d) (hd' : d ≤ 2 ^ a) {m : ℝ} (hcard : (Fintype.card ι : ℝ) ≤ m)
    (hm : (d : ℝ) * (a + 1) ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    |(psiPoly T c).eval t| ≤
      (psiPoly T c).eval 0 * Real.exp (44316202 * √(m * (d * (a + 1))) * t) := by
  set κ : ℝ := √(m * (d * (a + 1))) with hκ
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  have hdκ : (d : ℝ) ≤ κ := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (d : ℝ) ≤ d * (a + 1) := by
      nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    rw [sq]
    exact mul_le_mul (h1.trans hm) h1 (Nat.cast_nonneg d) hm0
  let z : Fin (a + 1) → ℝ := fun j => -(2 ^ (j : ℕ) * t) / Real.cosh (2 ^ (j : ℕ) * (100 * t))
  have hzabs (j) : |z j| = 2 ^ (j : ℕ) * t / Real.cosh (2 ^ (j : ℕ) * (100 * t)) := by
    simp only [z]
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (Real.cosh_pos _)]
  have hz1 (j) : |z j| ≤ 1 / 100 := by
    rw [hzabs, div_le_iff₀ (Real.cosh_pos _)]
    have := le_cosh_self (x := 2 ^ (j : ℕ) * (100 * t)) (by positivity)
    linarith
  have hz2 (j) : |z j| ≤ 2 ^ (j : ℕ) * t := by
    rw [hzabs]
    exact div_le_self (by positivity) (Real.one_le_cosh _)
  have hQ (x) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |(genPoly f z).eval x| ≤
      gen f (0 : Fin (a + 1) → ℝ) * Real.exp (44316002 * κ * t) := by
    have hT (j : Fin (a + 1)) :
        |z j * (Polynomial.Chebyshev.T ℝ (2 ^ (j : ℕ) : ℕ)).eval x| ≤ |z j| := by
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [← Real.cos_arccos hx.1 hx.2, Polynomial.Chebyshev.T_real_cos]
      exact Real.abs_cos_le_one _
    have hb := gen_bounds h hf hN hd hd' hcard hm ht (fun j => (hT j).trans (hz1 j))
      fun j => (hT j).trans (hz2 j)
    have h0 : 0 ≤ gen f (0 : Fin (a + 1) → ℝ) := by
      rw [gen_zero]; exact pair_nonneg hf fun _ _ => by positivity
    rw [eval_genPoly, abs_of_nonneg ((by positivity : (0 : ℝ) ≤ _).trans hb.1)]
    exact hb.2
  have hg := growth (natDegree_genPoly_le h hN z) hQ (u := 100 * t) (by positivity)
  have hend : (genPoly f z).eval (Real.cosh (100 * t)) = (psiPoly T c).eval t := by
    rw [eval_genPoly, ← gen_eq_psi h hN hd']
    congr 1
    funext j
    rw [Polynomial.Chebyshev.T_real_cosh]
    simp only [z]
    push_cast
    exact div_mul_cancel₀ _ (Real.cosh_pos _).ne'
  rw [hend, gen_zero_eq_psi h hN hd'] at hg
  refine hg.trans ?_
  have h0 : 0 ≤ (psiPoly T c).eval 0 := by
    rw [← gen_zero_eq_psi h hN hd', gen_zero]; exact pair_nonneg hf fun _ _ => by positivity
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h0
  push_cast
  nlinarith

/-- **Lemma 4.6, second bound** (4.13), for `t ≤ η / J`. -/
theorem le_psi (h : GridTrig d T c f) (hf : ∀ x, 0 ≤ f x) (hN : 8 * 2 ^ a ≤ N)
    (hd : 2 ^ a ≤ 2 * d) (hd' : d ≤ 2 ^ a) {m : ℝ} (hcard : (Fintype.card ι : ℝ) ≤ m)
    (hm : (d : ℝ) * (a + 1) ≤ m) {t : ℝ} (ht : 0 ≤ t) (ht' : 2 ^ a * t ≤ 1 / 100) :
    (psiPoly T c).eval 0 * Real.exp (-(44316202 * √(m * (d * (a + 1))) * t)) ≤
      (psiPoly T c).eval t := by
  have h1 (j : Fin (a + 1)) : |-(2 ^ (j : ℕ) * t)| = 2 ^ (j : ℕ) * t := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have hb := (gen_bounds h hf hN hd hd' hcard hm ht (z := fun j => -(2 ^ (j : ℕ) * t))
    (fun j => by
      rw [h1]
      refine le_trans ?_ ht'
      have : (2 : ℝ) ^ (j : ℕ) ≤ 2 ^ a :=
        pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.mp j.isLt)
      gcongr) fun j => (h1 j).le).1
  rw [gen_eq_psi h hN hd', gen_zero_eq_psi h hN hd'] at hb
  refine le_trans ?_ hb
  have h0 : 0 ≤ (psiPoly T c).eval 0 := by
    rw [← gen_zero_eq_psi h hN hd', gen_zero]; exact pair_nonneg hf fun _ _ => by positivity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h0
  have : 0 ≤ √(m * (d * (a + 1))) * t := by positivity
  linarith

/-- **Lemma 4.6, third bound** (4.14): `|Ψ(t)| ≤ (4t)^d max_{[0,1]} |Ψ|` for `t ≥ 1`. -/
theorem abs_eval_le_pow {Q : ℝ[X]} (hQ : Q.natDegree ≤ d) {B : ℝ}
    (hB : ∀ y ∈ Set.Icc (0 : ℝ) 1, |Q.eval y| ≤ B) {t : ℝ} (ht : 1 ≤ t) :
    |Q.eval t| ≤ (4 * t) ^ d * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by norm_num))
  have hu := Real.cosh_arcosh (show 1 ≤ 2 * t - 1 by linarith)
  have hu0 := Real.arcosh_nonneg (show 1 ≤ 2 * t - 1 by linarith)
  set u := Real.arcosh (2 * t - 1)
  have h := growth (Q := Q.comp (Polynomial.C (1 / 2) * Polynomial.X + Polynomial.C (1 / 2)))
    (D := d) (by
      refine Polynomial.natDegree_comp_le.trans ?_
      calc _ ≤ d * 1 := Nat.mul_le_mul hQ Polynomial.natDegree_linear_le
        _ = d := mul_one d) (B := B) (fun x hx => by
      rw [Polynomial.eval_comp]
      refine hB _ ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      constructor <;> linarith [hx.1, hx.2]) hu0
  rw [Polynomial.eval_comp, hu] at h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h
  rw [show 1 / 2 * (2 * t - 1) + 1 / 2 = t by ring] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hB0)
  rw [Real.exp_natCast_mul]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ d
  rw [Real.cosh_eq] at hu
  linarith [Real.exp_pos (-u)]

end Paper1Signs
