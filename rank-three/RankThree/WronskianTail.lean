module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! The quotient by a power of X and the truncated Wronskian.
A missing coefficient after removing each linear factor puts every
root of the original product among the roots of its upper part. -/

@[expose] public section
namespace RankThree.Wronskian
open Polynomial Finset
variable {K ι : Type} [Field K]

/-- Discard n low terms and shift exponents down by n. -/
noncomputable def upper (n : ℕ) (P : K[X]) := (divX^[n]) P

theorem upper_coeff (n : ℕ) (P : K[X]) (j : ℕ) :
    (upper n P).coeff j = P.coeff (j+n) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [show upper (n+1) P = (upper n P).divX from Function.iterate_succ_apply' _ _ _,
      coeff_divX, ih, show j+1+n = j+(n+1) by omega]

theorem upper_degree (n : ℕ) (P : K[X]) :
    (upper n P).natDegree = P.natDegree - n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show upper (n+1) P = (upper n P).divX from Function.iterate_succ_apply' _ _ _,
      natDegree_divX_eq_natDegree_tsub_one, ih, Nat.sub_sub]

theorem upper_nonzero {n : ℕ} {P : K[X]} (hn : n ≤ P.natDegree) (hp : P ≠ 0) :
    upper n P ≠ 0 := by
  intro h
  have he := upper_coeff n P (P.natDegree-n)
  rw [h, coeff_zero, Nat.sub_add_cancel hn, coeff_natDegree] at he
  exact (leadingCoeff_ne_zero.mpr hp) he.symm

theorem lower_degree {n : ℕ} (hn : 0 < n) (P : K[X]) :
    (P - X^n * upper n P).natDegree < n := by
  suffices (P - X^n * upper n P).natDegree ≤ n-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have h : n ≤ j := by omega
  rw [coeff_sub, coeff_X_pow_mul', ite_eq_left h, upper_coeff, Nat.sub_add_cancel h, sub_self]

theorem upper_linear {n : ℕ} (hn : 0 < n) (a : K) (Q : K[X]) :
    (upper n ((X - C a)*Q)).eval a = Q.coeff (n-1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he : upper (m+1) ((X - C a)*Q) = upper m Q - C a * upper (m+1) Q := by
    ext j
    rw [upper_coeff, sub_mul, coeff_sub, coeff_C_mul, coeff_sub, upper_coeff,
      coeff_C_mul, upper_coeff, ← Nat.add_assoc, coeff_X_mul]
  have hd := X_mul_divX_add (upper m Q)
  rw [show (upper m Q).divX = upper (m+1) Q from (Function.iterate_succ_apply' _ _ _).symm,
    upper_coeff, zero_add] at hd
  rw [he, ← hd, eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_mul, eval_C,
    add_sub_cancel_left, Nat.succ_sub_one]

variable [DecidableEq ι]

theorem product_upper_zero (s : Finset ι) (c : ι → K) {n : ℕ} (hn : 0 < n)
    (h : ∀ i ∈ s, (∏ j ∈ s.erase i, (X - C (c j))).coeff (n-1) = 0)
    {i : ι} (hi : i ∈ s) :
    (upper n (∏ j ∈ s, (X - C (c j)))).IsRoot (c i) := by
  rw [IsRoot, ← mul_prod_erase s _ hi, upper_linear hn, h i hi]

private theorem product_dvd (s : Finset ι) (c : ι → K) (G : K[X])
    (h : ∀ i ∈ s, G.IsRoot (c i)) :
    (∏ j ∈ s, (X - C (c j))) ∣ derivative (∏ j ∈ s, (X - C (c j))) * G := by
  rw [derivative_prod_finset, sum_mul]
  apply dvd_sum
  intro i hi
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (h i hi)
  rw [derivative_X_sub_C, mul_one, hQ, ← mul_assoc, prod_erase_mul _ _ hi]
  exact dvd_mul_right _ _

omit [DecidableEq ι] in
private theorem wronskian_zero {F G : K[X]} {n : ℕ} (hn : 0 < n)
    (hchar : (n : K) = 0) (hG : G = upper n F) (hF : n ≤ F.natDegree)
    (hd : F ∣ derivative F * G) : derivative F * G = F * derivative G := by
  let H := F - X^n * G
  have h₁ : H.natDegree < n := by unfold H; rw [hG]; exact lower_degree hn F
  have h₂ : G.natDegree = F.natDegree - n := by rw [hG, upper_degree]
  have he : derivative F * G - F * derivative G = derivative H * G - H * derivative G := by
    unfold H
    rw [map_sub, derivative_mul, derivative_X_pow, hchar, map_zero]
    ring
  apply sub_eq_zero.mp
  rw [he]
  by_contra hne
  have hdiv : F ∣ derivative H * G - H * derivative G := by
    rw [← he]
    exact dvd_sub hd (dvd_mul_right _ _)
  have := natDegree_le_of_dvd hdiv hne
  have ha : (derivative H * G).natDegree ≤ H.natDegree + G.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right
      ((natDegree_derivative_le H).trans (Nat.sub_le _ _)) _)
  have hb : (H * derivative G).natDegree ≤ H.natDegree + G.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_left
      ((natDegree_derivative_le G).trans (Nat.sub_le _ _)) _)
  have hc := natDegree_sub_le (derivative H * G) (H * derivative G)
  omega

theorem product_wronskian (s : Finset ι) (c : ι → K) {n : ℕ} (hn : 0 < n)
    (hchar : (n : K) = 0) (hs : n ≤ s.card)
    (h : ∀ i ∈ s, (∏ j ∈ s.erase i, (X - C (c j))).coeff (n-1) = 0) :
    let F := ∏ j ∈ s, (X - C (c j))
    derivative F * upper n F = F * derivative (upper n F) := by
  intro F
  apply wronskian_zero hn hchar rfl
  · unfold F
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (c i))]
    simpa using hs
  · exact product_dvd _ _ _ (fun _ hi => product_upper_zero s c hn h hi)

end RankThree.Wronskian
