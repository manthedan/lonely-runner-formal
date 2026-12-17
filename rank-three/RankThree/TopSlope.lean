module

public import RankThree.TopChoose
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Remove vertical factors and scale the other factors to be monic.
The resulting polynomial has one root for each nonvertical direction. -/

public section
namespace RankThree
open Finset Polynomial
variable {ι : Type} {p : ℕ} [Fact p.Prime]

theorem slope_vanishing (S : Finset ι) (a b : ι → ZMod p)
    (hab : ∀ i ∈ S, a i = 0 → b i ≠ 0) (m : ℕ)
    (h : (∏ i ∈ S, (C (a i) * X + C (b i))).coeff m = 0) :
    (∏ i ∈ S with a i ≠ 0, (X - C (-b i / a i))).coeff m = 0 := by
  let u (i : ι) := if a i = 0 then b i else a i
  have hu : ∏ i ∈ S, u i ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    unfold u
    split
    · exact hab i hi ‹_›
    · assumption
  have hf (i : ι) : C (a i) * X + C (b i) =
      C (u i) * (if a i ≠ 0 then X - C (-b i / a i) else 1) := by
    by_cases hi : a i = 0
    · simp [hi, u]
    simp only [u, ite_eq_right hi, ite_eq_left hi, mul_sub, ← C_mul, mul_div_cancel₀ _ hi, map_neg, sub_neg_eq_add]
  rw [prod_congr rfl (fun i _ => hf i), prod_mul_distrib, ← _root_.map_prod, coeff_C_mul,
    ← prod_filter] at h
  exact (mul_eq_zero.mp h).resolve_left hu

/-- If a two-coordinate target is missed, the middle coefficient vanishes. -/
theorem top_missed (S : Finset ι) (a b : ι → ZMod p) (s t : ZMod p)
    (hs : S.card = 2*p-2)
    (h : ∀ U ⊆ S, ∑ i ∈ U, a i = s → ∑ i ∈ U, b i ≠ t) :
    (∏ i ∈ S, (C (a i) * X + C (b i))).coeff (p-1) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have he := top_choose (p := p) (fun i => (a i).val) (fun i => (b i).val) S
    (p-1) (p-1) ((-s).val + (p-1)) ((-t).val + (p-1)) (by omega)
  simp only [ZMod.natCast_zmod_val] at he
  apply (mul_eq_zero.mp (he.symm.trans ?_)).resolve_left
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  apply sum_eq_zero
  intro U hU
  simp only [← Nat.add_assoc, choose_indicator (p := p) 1 (pow_one p).symm, Nat.cast_add,
    Nat.cast_sum, ZMod.natCast_zmod_val, ← sub_eq_add_neg, sub_eq_zero]
  split
  next h1 => rw [ite_eq_right (h U (mem_powerset.mp hU) h1), mul_zero]
  next => ring

end RankThree
