module

public import CoprimeThirds.UniformInterface

/-! # The cost of deleting exceptional edges

The load of an edge is the sum of the weights of its large common
residue coordinates. Its average is bounded by a summable tail.
-/

@[expose] public section
namespace CoprimeThirds.Removal
open Finset

lemma tail_bound (a : ℝ) (ha : 0 < a) :
    ∃ B : ℕ, ∀ d : ℕ, ∑ p ∈ (Primes d).filter (fun p => B < p), weight p ^ 2 ≤ a := by
  have hs : Summable (fun p : ℕ => weight p ^ 2) := by
    have hr : Summable (fun p : ℕ => (p:ℝ) ^ (-(2/3:ℝ) * (↑(2:ℕ):ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact hr.congr fun p => Real.rpow_mul_natCast (Nat.cast_nonneg _) _ _
  obtain ⟨S,hS⟩ := summable_iff_vanishing.mp hs (Set.Iio a) (Iio_mem_nhds ha)
  refine ⟨S.sup id, fun d => le_of_lt (hS _ ?_)⟩
  exact disjoint_left.mpr fun p hp hs => (mem_filter.mp hp).2.not_ge
    (show p ≤ S.sup id from le_sup (f:=id) hs)

lemma weight_large {p : ℕ} (hp : 0 < p) : 1 / (p : ℝ) ≤ weight p := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (by norm_num)

variable {m : ℕ} [NeZero m]

private lemma residue_mass (p : ℕ) (hp : p ∣ m) (x : ZMod m) :
    (∑ y : ZMod m, if x.val % p = y.val % p then weight p else 0) ≤ weight p ^ 2 * m := by
  let S := univ.filter fun y : ZMod m => x.val % p = y.val % p
  have h : Fixed p S := fun u hu v hv =>
    (mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2
  have hp0 := Nat.pos_of_dvd_of_pos hp (NeZero.pos m)
  have hc : (#S : ℝ) ≤ weight p * m := calc
    _ ≤ 1 / (p : ℝ) * m := by
      rw [one_div,le_inv_mul_iff₀ (by positivity)]
      exact fixed_bound hp h
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight_large hp0) (by positivity)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (weight_nonneg p)).trans_eq (by ring)

lemma sum_load {d B : ℕ} (hd : d ∣ m) (a : ℝ)
    (ht : ∑ p ∈ (Primes d).filter (fun p => B < p), weight p ^ 2 ≤ a) :
    ∑ x : ZMod m, ∑ y : ZMod m, load B d x y ≤ a * (m : ℝ)^2 := by
  have hx (x : ZMod m) : ∑ y : ZMod m, load B d x y ≤ a * m := by
    simp only [load,← filter_filter,sum_filter]
    rw [sum_comm]
    rw [sum_filter] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun p hp => ?_
    by_cases h : B < p
    · simp only [h,ite_true]
      exact residue_mass p ((Nat.mem_primeFactors.mp hp).2.1.trans hd) x
    simp [h]
  refine (sum_le_card_nsmul univ _ (a * m) (fun x _ => hx x)).trans_eq ?_
  rw [nsmul_eq_mul, card_univ, ZMod.card]
  ring

omit [NeZero m] in
lemma load_nonneg (B d : ℕ) (x y : ZMod m) : 0 ≤ load B d x y :=
  sum_nonneg fun p _ => weight_nonneg p

end CoprimeThirds.Removal
