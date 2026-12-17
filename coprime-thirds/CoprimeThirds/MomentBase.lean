module

public import CoprimeThirds.Weight

/-! # Local prime weights of an outlier

A divisor of n is tested only at the distinct prime factors that
also divide the outlier label. The inverse square of the resulting
weight is multiplicative over these independent tests.
-/

@[expose] public section
noncomputable section
namespace CoprimeThirds
open Finset

def weightX (n x : ℕ) : ℝ :=
  ∏ p ∈ (Nat.gcd n x).primeFactors, (1 - 1/(p:ℝ))

lemma weightX_pos (n x : ℕ) : 0 < weightX n x := by
  unfold weightX
  apply prod_pos
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))

lemma weightX_le_one (n x : ℕ) : weightX n x ≤ 1 := by
  unfold weightX
  refine prod_le_one₀ ?_ ?_
  · intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))
  · intro p _
    exact sub_le_self _ (by positivity)

lemma weightX_product (n : ℕ) [NeZero n] (x : ZMod n) :
    (weightX n x.val)⁻¹ ^ 2 =
      ∏ p ∈ n.primeFactors, if x ∈ hits n p then (1-1/(p:ℝ))⁻¹ ^ 2 else 1 := by
  have he : (Nat.gcd n x.val).primeFactors = n.primeFactors.filter fun p => x ∈ hits n p := by
    have hpos := Nat.gcd_pos_of_pos_left x.val (NeZero.pos n)
    ext p
    simp only [Nat.mem_primeFactors,Nat.dvd_gcd_iff,mem_filter,hits,mem_univ,true_and,
      and_assoc]
    have := NeZero.ne n
    have := hpos.ne'
    tauto
  rw [weightX,he,← prod_inv_distrib,← prod_pow,prod_filter]

variable {α : Type} [DecidableEq α] {P : Finset ℕ} {U : Finset α} {E : ℕ → Finset α}

/-- A product of functions of independent divisibility tests has a
factored first moment. The coefficients may be arbitrary reals. -/
theorem Trials.product (h : Trials P U E) (f : ℕ → ℝ) :
    (∑ x ∈ U, ∏ p ∈ P, if x ∈ E p then f p else 1) =
      U.card * ∏ p ∈ P, (1 + (f p - 1)/p) := by
  induction P using Finset.strongInductionOn generalizing U with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with hP|⟨p,hp⟩
    · simp [hP]
    let g (x : α) := ∏ q ∈ P.erase p, if x ∈ E q then f q else 1
    have he : (∑ x ∈ U, ∏ p ∈ P, if x ∈ E p then f p else 1) =
        (∑ x ∈ U \ E p, g x) + f p * (∑ x ∈ U ∩ E p, g x) := by
      rw [← sum_sdiff (show U ∩ E p ⊆ U from inter_subset_left),sdiff_inter_self_left,mul_sum]
      congr 1
      · apply sum_congr rfl
        intro x hx
        rw [← mul_prod_erase _ _ hp,ite_eq_right (mem_sdiff.mp hx).2,one_mul]
      · apply sum_congr rfl
        intro x hx
        rw [← mul_prod_erase _ _ hp,ite_eq_left (mem_inter.mp hx).2]
    rw [he]
    unfold g
    rw [ih _ (erase_ssubset hp) (h.miss hp),ih _ (erase_ssubset hp) (h.hit hp),
      h.card_miss hp,h.card_hit hp,← mul_prod_erase P (fun q => 1 + (f q - 1)/q) hp]
    ring

end CoprimeThirds
