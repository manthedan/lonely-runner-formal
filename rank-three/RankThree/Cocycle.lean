module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The approximate character in §3. The cyclic average has integral value
because the modulus is a multiple of the exponent. Consequently the whole
argument can be carried out in the integers. -/
public section
namespace RankThree
open Finset

theorem small_unique {e : ℕ} {x y M : ℤ} (he : 2*M < e)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (h : (x : ZMod e) = y) : x = y := by
  have hdiv := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff x y e).mp h)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by
    have := abs_le.mp hx
    have := abs_le.mp hy
    omega)
  omega

variable {G : Type} [AddCommGroup G] {e p : ℕ}

private theorem cyclic_integral (hp : p ∣ e) (hG : ∀ x : G, p • x = 0)
    (F : G → ZMod e) (D : G → G → ℤ)
    (hd : ∀ x y, (D x y : ZMod e) = F x + F y - F (x+y)) (x : G) :
    (p : ℤ) ∣ ∑ i ∈ range p, D x (i • x) := by
  let f := (ZMod.castHom hp (ZMod p)) ∘ F
  have h : ((∑ i ∈ range p, D x (i • x) : ℤ) : ZMod p) = 0 := by
    have h1 (i : ℕ) : (D x (i • x) : ZMod p) = f x + (f (i • x) - f ((i+1) • x)) := by
      have ht := congrArg (ZMod.castHom hp (ZMod p)) (hd x (i • x))
      simpa only [f, Function.comp_apply, map_intCast, map_add, map_sub, succ_nsmul,
        add_comm (i • x), add_sub_assoc] using ht
    rw [Int.cast_sum]
    simp_rw [h1]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      sum_range_sub' (fun n => f (n • x))]
    simp [hG]
  have h' := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff 0 (∑ i ∈ range p, D x (i • x)) p).mp
    (by rw [Int.cast_zero, h]))
  simpa using h'

theorem approximate_character [Fintype G] {M : ℤ} (hp : p ∣ e) (hp' : 0 < p)
    (hG : ∀ x : G, p • x = 0) (he : 4*M < e) (F : G → ZMod e)
    (h : ∀ x y, ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = F x + F y - F (x+y)) :
    ∃ χ : G →+ ZMod e, ∀ x, ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = F x - χ x := by
  choose D hb hd using h
  have hc (x y z : G) : D x y + D (x+y) z = D x (y+z) + D y z := by
    apply small_unique (M := 2*M) (e := e) (by omega)
    · exact (abs_add_le _ _).trans (by linarith [hb x y, hb (x+y) z])
    · exact (abs_add_le _ _).trans (by linarith [hb x (y+z), hb y z])
    simp only [Int.cast_add, hd, add_assoc]
    ring
  let b (x : G) := ∑ z, D x z
  let N : ℤ := Fintype.card G
  have havg (x y : G) : N * D x y + b (x+y) = b x + b y := by
    have hh := sum_congr (s₁ := univ) rfl fun z _ => hc x y z
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_add_distrib,
      show ∑ z, D x (y+z) = b x from Equiv.sum_comp (Equiv.addLeft y) (D x)] at hh
    exact hh
  let a (x : G) := (∑ i ∈ range p, D x (i • x)) / (p : ℤ)
  have hN : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := G))
  have ha (x : G) : N * a x = b x := by
    apply mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0)
    rw [mul_left_comm, show (p : ℤ)*a x = ∑ i ∈ range p, D x (i • x) from
      Int.mul_ediv_cancel' (cyclic_integral hp hG F D hd x), mul_sum]
    have h1 (i : ℕ) : N * D x (i • x) = b x + (b (i • x) - b ((i+1) • x)) := by
      rw [succ_nsmul, add_comm _ x]
      linarith [havg x (i • x)]
    simp_rw [h1]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      sum_range_sub' (fun n => b (n • x))]
    simp [hG]
  have hadd (x y : G) : D x y = a x + a y - a (x+y) := by
    apply mul_left_cancel₀ hN.ne'
    rw [mul_sub, mul_add, ha, ha, ha]
    linarith [havg x y]
  let χ := AddMonoidHom.mk' (fun x => F x - (a x : ZMod e)) (by
    intro x y
    have hh := hd x y
    rw [hadd, Int.cast_sub, Int.cast_add] at hh
    linear_combination hh)
  refine ⟨χ, fun x => ⟨a x, ?_, ?_⟩⟩
  · apply le_of_mul_le_mul_left _ hN
    rw [← abs_of_pos hN, ← abs_mul, ha, abs_of_pos hN]
    apply (abs_sum_le_sum_abs (D x) univ).trans
    simpa only [card_univ, nsmul_eq_mul, N] using
      sum_le_card_nsmul univ (fun z => |D x z|) M (fun z _ => hb x z)
  · change _ = F x - (F x - (a x : ZMod e))
    simp

end RankThree
