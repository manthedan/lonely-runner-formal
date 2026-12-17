module

public import RankThree.TopSlope
import Mathlib.Data.Nat.Choose.Lucas

/-! The top coefficient of the second-digit obstruction.
Lucas's identity combines the zero indicator and the digit into one
binomial coefficient with bottom 2p−1. -/

public section
namespace RankThree
open Finset Polynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type}

private theorem digit_zero {n : ℕ} (h : (n : ZMod p) = 0 → (n : ZMod (p^2)) = 0) :
    ((n + (p-1)).choose (2*p-1) : ZMod p) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  by_cases hn : (n : ZMod p) = 0
  · have ht : 2*p-1 < p^2 := by rw [sq]; have := Nat.mul_le_mul_right p hp; omega
    have hm := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (h hn))
    rw [← choose_mod ht, Nat.add_mod, hm, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hmod : (2*p-1) % p = p-1 := by
    rw [show 2*p-1 = p+(p-1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hchoose : (((n+(p-1)) % p).choose (p-1) : ZMod p) = 0 := by
    have ht := choose_mod (p := p) (k := 1) (j := p-1) (by rw [pow_one]; omega) (n + (p-1))
    rw [pow_one] at ht
    rw [ht, choose_indicator 1 (pow_one p).symm, ite_eq_right hn]
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr Choose.choose_modEq_choose_mod_mul_choose_div_nat,
    hmod, Nat.cast_mul, hchoose, zero_mul]

private theorem digit_cast (x : ℤ) :
    (((x : ZMod (p^2)).val : ℕ) : ZMod p) = x := by
  have h : p ∣ p^2 := by rw [sq]; exact dvd_mul_right _ _
  have := congrArg (ZMod.castHom h (ZMod p)) (ZMod.natCast_zmod_val (x : ZMod (p^2)))
  rw [map_natCast, map_intCast] at this
  exact this

theorem digit_top (s : Finset ι) (a b : ι → ZMod p) (x : ι → ℤ)
    (hs : s.card = 3*p-2)
    (hx : ∀ i ∈ s, (x i : ZMod p) = a i)
    (hz : ∀ I ⊆ s, ∑ i ∈ I, a i = 0 → ∑ i ∈ I, b i = 0 → (p:ℤ)^2 ∣ ∑ i ∈ I, x i) :
    (∏ i ∈ s, (C (a i)*X + C (b i))).coeff (2*p-1) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  let u := fun i => (x i : ZMod (p^2)).val
  have hu (i : ι) (hi : i ∈ s) : (u i : ZMod p) = a i := (digit_cast _).trans (hx i hi)
  have he := top_choose (p := p) u (fun i => (b i).val) s (2*p-1) (p-1)
    (p-1) (p-1) (by omega)
  rw [prod_congr rfl (show ∀ i ∈ s, C (u i : ZMod p)*X + C ((b i).val : ZMod p) =
      C (a i)*X + C (b i) from fun i hi => by rw [hu i hi, ZMod.natCast_zmod_val])] at he
  apply (mul_eq_zero.mp (he.symm.trans ?_)).resolve_left
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  apply sum_eq_zero
  intro I hI
  have hi := mem_powerset.mp hI
  rw [choose_indicator 1 (pow_one p).symm, Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val]
  split
  next hb =>
    have hzero : ((∑ i ∈ I, u i : ℕ) : ZMod p) = 0 →
        ((∑ i ∈ I, u i : ℕ) : ZMod (p^2)) = 0 := by
      intro ha
      rw [Nat.cast_sum, sum_congr rfl (fun i h => hu i (hi h))] at ha
      simp only [Nat.cast_sum, u, ZMod.natCast_zmod_val, ← Int.cast_sum]
      obtain ⟨k, hk⟩ := hz I hi ha hb
      rw [hk, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow,
        ZMod.natCast_self, zero_mul]
    rw [digit_zero hzero, mul_zero, zero_mul]
  next => simp

end RankThree
