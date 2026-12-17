module

public import RankThree.AlternatingShift
public import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Simultaneously realize rational and integer labels by congruences.
With common denominator b choose q = 1 + pbt. Then q·c − pt·(b·x)
represents c modulo p and x modulo q, for arbitrarily large t. -/

public section
namespace RankThree
open Finset

variable {ι : Type}

private theorem clear_rational_labels (S : Finset ι) (x : ι → ℚ) :
    ∃ b : ℕ, 0 < b ∧ ∃ v : ι → ℤ, ∀ i ∈ S, (v i : ℚ) = b * x i := by
  let b := ∏ i ∈ S, (x i).den
  have hb : 0 < b := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr
    fun i _ => (x i).den_pos.ne')
  let v := fun i => ((b / (x i).den : ℕ) : ℤ) * (x i).num
  refine ⟨b, hb, v, ?_⟩
  intro i hi
  have hd : (x i).den ∣ b := dvd_prod_of_mem (fun j => (x j).den) hi
  unfold v
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num, ← mul_assoc, ← Nat.cast_mul,
    Nat.div_mul_cancel hd]

theorem rational_crt {p : ℕ} [Fact p.Prime] (S : Finset ι) (P : Finset ι → Prop)
    (x : ι → ℚ) (c : ι → ℤ) (f : Finset ι → ℤ)
    (hx : ∀ I ⊆ S, P I → (∑ i ∈ I, x i) = (f I : ℚ))
    (hc : ∀ I ⊆ S, P I → (p : ℤ) ∣ f I - ∑ i ∈ I, c i)
    (N : ℕ) :
    ∃ q : ℕ, N < q ∧ ∃ a : ι → ZMod (p*q), ∀ I ⊆ S, P I →
      (f I : ZMod (p*q)) = ∑ i ∈ I, a i := by
  obtain ⟨b,hb,v,hv⟩ := clear_rational_labels S x
  let q := 1 + N * (p*b)
  let a := fun i => (q : ℤ) * c i - (N : ℤ) * p * v i
  have hN := Nat.le_mul_of_pos_right N (Nat.mul_pos (Fact.out : p.Prime).pos hb)
  refine ⟨q, by unfold q; omega, fun i => (a i : ZMod (p*q)), ?_⟩
  intro I hi hP
  have hsum : (∑ i ∈ I, v i) = (b : ℤ) * f I := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum, sum_congr rfl (fun i h => hv i (hi h)), ← mul_sum, hx I hi hP,
      Int.cast_mul, Int.cast_natCast]
  rw [← Int.cast_sum, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
  obtain ⟨k,hk⟩ := hc I hi hP
  refine ⟨k, ?_⟩
  unfold a
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hsum]
  calc
    _ = (q : ℤ) * (f I - ∑ i ∈ I, c i) := by
      unfold q
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring
    _ = _ := by rw [hk, Nat.cast_mul]; ring

end RankThree
