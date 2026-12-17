module

public import CoprimeThirds.MomentBase

/-! # A uniform inverse-square moment

Each local contribution can be bounded exponentially by a telescoping
difference. Including two among the primes gives a bound valid at
every positive order, with the same constant. -/

@[expose] public section
noncomputable section
namespace CoprimeThirds
open Finset

private def factor (p : ℝ) := 1 + ((1-1/p)⁻¹ ^ 2 - 1) / p

private lemma local_bound {p : ℝ} (hp : 2 ≤ p) :
    0 ≤ factor p ∧ factor p ≤ Real.exp (3/(p-1) - 3/p) := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p-1 := by linarith
  have h : factor p = 1 + (2*p-1)/(p*(p-1)^2) := by
    unfold factor
    rw [show 1-1/p = (p-1)/p by field_simp]
    field_simp
    ring
  rw [h]
  constructor
  · have : 0 ≤ 2*p-1 := by linarith
    positivity
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [add_comm,add_le_add_iff_right]
  field_simp
  linarith

private lemma product_bound {P : Finset ℕ} {q : ℕ} (hq : 2 ≤ q) (hP : ∀ p ∈ P, q ≤ p) :
    (∏ p ∈ P, factor p) ≤ Real.exp (3/((q:ℝ)-1)) := by
  induction P using Finset.strongInductionOn generalizing q with
  | _ P ih =>
    have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
    rcases P.eq_empty_or_nonempty with h|h
    · rw [h,prod_empty]
      exact Real.one_le_exp (div_nonneg (by norm_num) (by linarith))
    let p := P.min' h
    have hp : p ∈ P := P.min'_mem h
    have hqp := hP _ hp
    have hp' : (q:ℝ) ≤ p := by exact_mod_cast hqp
    have ht : ∀ k ∈ P.erase p, p+1 ≤ k := by
      intro k hk
      obtain ⟨hne,hk⟩ := mem_erase.mp hk
      have : p ≤ k := P.min'_le _ hk
      omega
    have hi := ih _ (erase_ssubset hp) (by omega : 2 ≤ p+1) ht
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hi
    obtain ⟨h₀,h₁⟩ := local_bound (by linarith : (2:ℝ) ≤ p)
    rw [← mul_prod_erase P _ hp]
    refine (mul_le_mul_of_nonneg_left hi h₀).trans
      ((mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add, sub_add_cancel]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num)
      (by linarith) (by linarith))

theorem inverse_square_weightX (n : ℕ) [NeZero n] :
    (∑ x : ZMod n, (weightX n x.val)⁻¹ ^ 2) ≤ Real.exp 3 * n := by
  simp_rw [weightX_product]
  rw [(full_trials n).product (fun p => (1-1/(p:ℝ))⁻¹ ^ 2),card_univ,ZMod.card,mul_comm]
  have h := product_bound (P := n.primeFactors) (by decide : 2 ≤ 2)
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  norm_num at h
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem weightX_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      (∑ x : ZMod n, (weightX n x.val)⁻¹ ^ 2) ≤ C * n :=
  ⟨Real.exp 3, Real.exp_pos _,inverse_square_weightX⟩

end CoprimeThirds
