module

public import Paper1WeightedSigns.Cube
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The square case of the weighted sign inequality (Theorem 1.2)

Groups are indexed by a finite type `κ`; group `j` has `n j` signs and weight `w j`, and
`S n j = ∑ᵢ σ_{j,i}`. If `f` has weighted degree at most `D / 2` then
`E[f² ∑ⱼ wⱼ Sⱼ² / nⱼ] ≤ (2 D + 2 ∑ⱼ wⱼ) E[f²]`.

For the scales `1, 2, 4, …, J` of the manuscript `∑ⱼ wⱼ = 2J - 1`, so the constant is
`2 D + 4 J - 2`. For the scales `1, 2, 3, …, J` it is `2 D + J (J + 1)`; the constant
`2 D + 4 J - 2` is false there for every `J ≥ 7` (`consecutive_scales_counterexample`).
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open Finset
open scoped BigOperators

variable {κ : Type*}

/-- The group sum `Sⱼ = ∑ᵢ σ_{j,i}`. -/
def S (n : κ → ℕ) (j : κ) (σ : (Σ j, Fin (n j)) → ℤˣ) : ℝ := ∑ i : Fin (n j), sgn ⟨j, i⟩ σ

/-- `f` is a linear combination of monomials `∏_{(j,i) ∈ I} σ_{j,i}` with `∑_{(j,i) ∈ I} wⱼ ≤ r`. -/
def WeightedDegLE [Fintype κ] (n : κ → ℕ) (w : κ → ℝ) (r : ℝ)
    (f : ((Σ j, Fin (n j)) → ℤˣ) → ℝ) : Prop :=
  ∃ c : Finset (Σ j, Fin (n j)) → ℝ, (∀ I, c I ≠ 0 → ∑ x ∈ I, w x.1 ≤ r) ∧
    ∀ σ, f σ = ∑ I, c I * chi I σ

/-- The value of a polynomial in the variables `x_{j,i}` at a point of the cube. -/
def cubeEval {n : κ → ℕ} (p : MvPolynomial (Σ j, Fin (n j)) ℝ) (σ : (Σ j, Fin (n j)) → ℤˣ) : ℝ :=
  MvPolynomial.eval (fun x => sgn x σ) p

theorem sgn_pow {ι : Type*} (i : ι) (σ : ι → ℤˣ) (m : ℕ) :
    sgn i σ ^ m = if Odd m then sgn i σ else 1 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [pow_succ, pow_mul, sgn_sq, one_pow, one_mul]
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp h
    rw [← two_mul, pow_mul, sgn_sq, one_pow]

/-- Reducing `σ² = 1` does not raise the weighted degree. -/
theorem weightedDegLE_of_polynomial [Fintype κ] {n : κ → ℕ} {w : κ → ℝ} (hw : ∀ j, 0 ≤ w j) {r : ℝ}
    {p : MvPolynomial (Σ j, Fin (n j)) ℝ} (hp : ∀ m ∈ p.support, ∑ x, m x * w x.1 ≤ r) :
    WeightedDegLE n w r (cubeEval p) := by
  classical
  let odd (m : (Σ j, Fin (n j)) →₀ ℕ) : Finset (Σ j, Fin (n j)) := univ.filter fun x => Odd (m x)
  refine ⟨fun I => ∑ m ∈ p.support with odd m = I, p.coeff m, fun I hI => ?_, fun σ => ?_⟩
  · obtain ⟨m, hm, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
    obtain ⟨hmp, rfl⟩ := Finset.mem_filter.mp hm
    refine le_trans ?_ (hp m hmp)
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · exact le_mul_of_one_le_left (hw _) (by exact_mod_cast h.pos)
    · exact mul_nonneg (Nat.cast_nonneg _) (hw _)
  · have hm (m : (Σ j, Fin (n j)) →₀ ℕ) : ∏ x, sgn x σ ^ m x = chi (odd m) σ := by
      rw [chi, Finset.prod_filter]
      exact Finset.prod_congr rfl fun x _ => sgn_pow x σ _
    rw [cubeEval, MvPolynomial.eval_eq', ← Finset.sum_fiberwise (g := odd)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m h => by rw [hm, (Finset.mem_filter.mp h).2]

variable [Fintype κ] [DecidableEq κ]

/-- A bound for every function on the cube, with no degree hypothesis. The last sum is
`∑ⱼ wⱼ (1 - 1/nⱼ) ∑ᵢ E[(L_{j,i} f)²]`, where `L_{j,i} f` is the part of `f` depending on
`σ_{j,i}`. -/
theorem sq_le_influences (n : κ → ℕ) (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (f : ((Σ j, Fin (n j)) → ℤˣ) → ℝ) :
    𝔼 σ, f σ ^ 2 * ∑ j, w j * S n j σ ^ 2 / n j ≤ 2 * (∑ j, w j) * 𝔼 σ, f σ ^ 2 +
      4 * ∑ j, w j * (1 - 1 / n j) * ∑ i, 𝔼 σ, Lap ⟨j, i⟩ f σ ^ 2 := by
  have key (j : κ) : ∑ σ, w j * (S n j σ ^ 2 * f σ ^ 2) / n j ≤
      2 * w j * ∑ σ, f σ ^ 2 +
        4 * (w j * (1 - 1 / n j) * ∑ i, ∑ σ, Lap ⟨j, i⟩ f σ ^ 2) := by
    rcases Nat.eq_zero_or_pos (n j) with h0 | hpos
    · have : IsEmpty (Fin (n j)) := by rw [h0]; infer_instance
      simp only [h0, Nat.cast_zero, div_zero, Finset.sum_const_zero, Finset.univ_eq_empty,
        Finset.sum_empty, mul_zero, add_zero]
      exact mul_nonneg (mul_nonneg zero_le_two (hw j)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hn : (0 : ℝ) < n j := by exact_mod_cast hpos
      have h := sum_sq_mul_le (univ.map ⟨Sigma.mk j, sigma_mk_injective⟩) f
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.sum_map,
        Function.Embedding.coeFn_mk] at h
      change ∑ σ, S n j σ ^ 2 * f σ ^ 2 ≤ _ at h
      rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
      have h' : (∑ σ, S n j σ ^ 2 * f σ ^ 2) / n j ≤ 2 * ∑ σ, f σ ^ 2 +
          4 * ((1 - 1 / n j) * ∑ i, ∑ σ, Lap ⟨j, i⟩ f σ ^ 2) := by
        rw [div_le_iff₀ hn]
        refine h.trans_eq ?_
        field_simp
      calc w j * ((∑ σ, S n j σ ^ 2 * f σ ^ 2) / n j) ≤ w j * _ :=
            mul_le_mul_of_nonneg_left h' (hw j)
        _ = _ := by ring
  simp only [Fintype.expect_eq_sum_div_card]
  have hswap : ∑ σ, f σ ^ 2 * ∑ j, w j * S n j σ ^ 2 / n j =
      ∑ j, ∑ σ, w j * (S n j σ ^ 2 * f σ ^ 2) / n j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ univ) => key j
  rw [← hswap, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [← Finset.sum_div]
  rw [← mul_div_assoc]
  simp only [← mul_div_assoc]
  rw [← Finset.sum_div, ← mul_div_assoc, ← add_div]
  gcongr

theorem expect_sq_nonneg {α : Type*} [Fintype α] (f : α → ℝ) : 0 ≤ 𝔼 σ, f σ ^ 2 :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

/-- **Square case of the weighted sign inequality**, for any finite set of groups with any
nonnegative weights: if `f` has weighted degree at most `r`, then
`E[f² ∑ⱼ wⱼ Sⱼ² / nⱼ] ≤ (4 r + 2 ∑ⱼ wⱼ) E[f²]`. -/
theorem weighted_sq_le (n : κ → ℕ) (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j) {r : ℝ}
    {f : ((Σ j, Fin (n j)) → ℤˣ) → ℝ} (hf : WeightedDegLE n w r f) :
    𝔼 σ, f σ ^ 2 * ∑ j, w j * S n j σ ^ 2 / n j ≤ (4 * r + 2 * ∑ j, w j) * 𝔼 σ, f σ ^ 2 := by
  obtain ⟨c, hc, hs⟩ := hf
  have h1 := sum_weight_Lap_le (fun x : Σ j, Fin (n j) => w x.1) (r := r) c hc
  simp only [← hs] at h1
  rw [Fintype.sum_sigma] at h1
  have h2 : ∑ j, w j * (1 - 1 / n j) * ∑ i, 𝔼 σ, Lap ⟨j, i⟩ f σ ^ 2 ≤ r * 𝔼 σ, f σ ^ 2 := by
    simp only [Fintype.expect_eq_sum_div_card]
    rw [← mul_div_assoc]
    refine le_trans ?_ (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _))
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    change _ ≤ ∑ i : Fin (n j), w j * ∑ σ, Lap ⟨j, i⟩ f σ ^ 2
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact mul_le_of_le_one_right (hw j) (sub_le_self _ (by positivity))
  have := sq_le_influences n w hw f
  linarith

/-- The same inequality for a polynomial `p` in the signs, not necessarily multilinear, with natural
number weights and weighted degree at most `D / 2`. -/
theorem weighted_sq_le_polynomial (n : κ → ℕ) (w : κ → ℕ) (D : ℕ)
    (p : MvPolynomial (Σ j, Fin (n j)) ℝ)
    (hp : 2 * p.weightedTotalDegree (fun x => w x.1) ≤ D) :
    𝔼 σ, cubeEval p σ ^ 2 * ∑ j, w j * S n j σ ^ 2 / n j ≤
      (2 * D + 2 * ∑ j, (w j : ℝ)) * 𝔼 σ, cubeEval p σ ^ 2 := by
  have hdeg : WeightedDegLE n (fun j => (w j : ℝ)) ((D : ℝ) / 2) (cubeEval p) := by
    refine weightedDegLE_of_polynomial (fun j => Nat.cast_nonneg _) fun m hm => ?_
    have h1 := MvPolynomial.le_weightedTotalDegree (fun x : Σ j, Fin (n j) => w x.1) hm
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
    simp only [smul_eq_mul] at h1
    have h2 : 2 * ∑ x, m x * w x.1 ≤ D := by omega
    have h3 : (2 : ℝ) * ∑ x, (m x : ℝ) * w x.1 ≤ D := by exact_mod_cast h2
    linarith
  have h := weighted_sq_le n _ (fun j => Nat.cast_nonneg (w j)) hdeg
  refine h.trans_eq ?_
  ring

/-- **Theorem 1.2 for `F = f²`**, with the scales `1, 2, 4, …, J = 2ᵃ` of the manuscript: if `f` has
weighted degree at most `D / 2`, then `E[f² ∑ⱼ j Sⱼ² / nⱼ] ≤ (2 D + 4 J - 2) E[f²]`. -/
theorem weighted_sign_inequality_sq (a : ℕ) (n : Fin (a + 1) → ℕ) (D : ℕ)
    (p : MvPolynomial (Σ j, Fin (n j)) ℝ)
    (hp : 2 * p.weightedTotalDegree (fun x => 2 ^ (x.1 : ℕ)) ≤ D) :
    𝔼 σ, cubeEval p σ ^ 2 * ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ ^ 2 / n j ≤
      (2 * D + 4 * 2 ^ a - 2) * 𝔼 σ, cubeEval p σ ^ 2 := by
  have h := weighted_sq_le_polynomial n (fun j => 2 ^ (j : ℕ)) D p hp
  have hg : ∑ j : Fin (a + 1), (2 : ℝ) ^ (j : ℕ) = 2 * 2 ^ a - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ) ^ j) (a + 1), geom_sum_eq (by norm_num)]
    ring
  push_cast at h
  rw [hg] at h
  exact h.trans_eq (by ring)

/-- Theorem 1.2 for sums of squares `F = ∑ₖ fₖ²` of functions of weighted degree at most `D / 2`. -/
theorem weighted_sign_inequality_sos {τ : Type*} [Fintype τ] (a : ℕ) (n : Fin (a + 1) → ℕ) (D : ℕ)
    (p : τ → MvPolynomial (Σ j, Fin (n j)) ℝ)
    (hp : ∀ k, 2 * (p k).weightedTotalDegree (fun x => 2 ^ (x.1 : ℕ)) ≤ D) :
    𝔼 σ, (∑ k, cubeEval (p k) σ ^ 2) * ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ ^ 2 / n j ≤
      (2 * D + 4 * 2 ^ a - 2) * 𝔼 σ, ∑ k, cubeEval (p k) σ ^ 2 := by
  simp only [Finset.sum_mul]
  rw [Finset.expect_sum_comm, Finset.expect_sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => weighted_sign_inequality_sq a n D (p k) (hp k)

theorem sum_consecutive (J : ℕ) : ∑ j : Fin J, ((j : ℕ) + 1 : ℝ) = J * (J + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) + 1) J]
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The scales `1, 2, 3, …, J`: the constant becomes `2 D + J (J + 1)`. -/
theorem weighted_sq_le_consecutive (J : ℕ) (n : Fin J → ℕ) (D : ℕ)
    (p : MvPolynomial (Σ j, Fin (n j)) ℝ)
    (hp : 2 * p.weightedTotalDegree (fun x => (x.1 : ℕ) + 1) ≤ D) :
    𝔼 σ, cubeEval p σ ^ 2 * ∑ j : Fin J, ((j : ℕ) + 1 : ℝ) * S n j σ ^ 2 / n j ≤
      (2 * D + J * (J + 1)) * 𝔼 σ, cubeEval p σ ^ 2 := by
  have h := weighted_sq_le_polynomial n (fun j => (j : ℕ) + 1) D p hp
  push_cast at h
  rw [sum_consecutive] at h
  exact h.trans_eq (by ring)

/-- With the scales `1, 2, 3, …, J` in place of `1, 2, 4, …, J`, the constant `2 D + 4 J - 2` is
wrong for every `J ≥ 7`: take one sign in each group, `D = 0` and `f = 1`. -/
theorem consecutive_scales_counterexample (J : ℕ) (hJ : 7 ≤ J) :
    ∃ (n : Fin J → ℕ) (p : MvPolynomial (Σ j, Fin (n j)) ℝ),
      2 * p.weightedTotalDegree (fun x => (x.1 : ℕ) + 1) ≤ 0 ∧
      (2 * (0 : ℕ) + 4 * J - 2 : ℝ) * 𝔼 σ, cubeEval p σ ^ 2 <
        𝔼 σ, cubeEval p σ ^ 2 * ∑ j : Fin J, ((j : ℕ) + 1 : ℝ) * S n j σ ^ 2 / n j := by
  refine ⟨fun _ => 1, 1, ?_, ?_⟩
  · rw [show (1 : MvPolynomial (Σ _ : Fin J, Fin 1) ℝ) = MvPolynomial.monomial 0 1 from rfl]
    simp [MvPolynomial.weightedTotalDegree]
  · have hS (j : Fin J) (σ : (Σ _ : Fin J, Fin 1) → ℤˣ) : S (fun _ : Fin J => 1) j σ ^ 2 = 1 := by
      simp [S, sgn_sq]
    simp only [cubeEval, map_one, one_pow, one_mul, hS, mul_one, Nat.cast_one, div_one]
    rw [Fintype.expect_const, Fintype.expect_const, sum_consecutive]
    have : (7 : ℝ) ≤ J := by exact_mod_cast hJ
    push_cast
    nlinarith

end Paper1Signs
