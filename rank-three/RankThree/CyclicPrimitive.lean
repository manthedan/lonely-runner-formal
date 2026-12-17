module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Integrating a bounded difference on a prime cycle. The integral of the
defects over the full orbit is divisible by the period, so subtracting
the average leaves an integer difference with total zero. -/

public section
namespace RankThree
open Finset

variable {p e : ℕ} [Fact p.Prime]

private theorem orbit_index (a : ZMod p) (ha : a ≠ 0) (t : ZMod p) :
    ∃ n : ℕ, n < p ∧ n • a = t :=
  ⟨(t/a).val, ZMod.val_lt _, by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha]⟩

private theorem primitive_exists (a : ZMod p) (ha : a ≠ 0) (D : ZMod p → ℤ)
    (hD : ∑ i ∈ range p, D (i • a) = 0) :
    ∃ H : ZMod p → ℤ, H 0 = 0 ∧ ∀ t, H (t+a) - H t = D t := by
  let F (n : ℕ) := ∑ i ∈ range n, D (i • a)
  let H (t : ZMod p) := F (t/a).val
  have hz : H 0 = 0 := by simp [H, F]
  have he (n : ℕ) (hn : n ≤ p) : H (n • a) = F n := by
    rcases hn.eq_or_lt with rfl | hlt
    · rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, hz]
      exact hD.symm
    · unfold H
      rw [nsmul_eq_mul, mul_div_cancel_right₀ _ ha, ZMod.val_natCast_of_lt hlt]
  refine ⟨H, hz, fun t => ?_⟩
  obtain ⟨n, hn, rfl⟩ := orbit_index a ha t
  rw [← succ_nsmul, he _ hn, he _ hn.le]
  simp [F, sum_range_succ]

private theorem additive_of_step (a : ZMod p) (ha : a ≠ 0)
    (f : ZMod p → ZMod e) (hf : f 0 = 0) (d : ZMod e) (hd : ∀ t, f (t+a) = f t + d) :
    ∀ x y, f (x+y) = f x + f y := by
  intro x y
  obtain ⟨n, -, rfl⟩ := orbit_index a ha y
  induction n with
  | zero => simp [hf]
  | succ n ih => rw [succ_nsmul, ← add_assoc, hd, ih, hd, add_assoc]

/-- A bounded correction of the modular primitive, up to a character.
The output bound controls each step in the specified direction. -/
theorem cyclic_primitive (hpe : p ∣ e) {M : ℤ} (a : ZMod p) (ha : a ≠ 0) (c : ZMod e)
    (B : ZMod p → ZMod e) (hb : B 0 = 0)
    (h : ∀ t, ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = B t + c - B (t+a)) :
    ∃ (χ : ZMod p →+ ZMod e) (H : ZMod p → ℤ), H 0 = 0 ∧
      (∀ t, (H t : ZMod e) = B t - χ t) ∧ ∀ t, |H (t+a) - H t| ≤ 2*M := by
  choose D hD he using h
  let f := (ZMod.castHom hpe (ZMod p)) ∘ B
  have hd (i : ℕ) : (D (i • a) : ZMod p) =
      ZMod.castHom hpe (ZMod p) c + (f (i • a) - f ((i+1) • a)) := by
    have hh := congrArg (ZMod.castHom hpe (ZMod p)) (he (i • a))
    simp only [map_intCast, map_add, map_sub] at hh
    rw [hh, succ_nsmul]
    simp only [f, Function.comp_apply]
    ring
  have hdvd : (p : ℤ) ∣ ∑ i ∈ range p, D (i • a) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
    simp_rw [hd]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      sum_range_sub' (fun i => f (i • a))]
    simp [nsmul_eq_mul]
  obtain ⟨x, hx⟩ := hdvd
  have hbound : |x| ≤ M := by
    have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp, ← abs_mul, hx.symm, abs_of_pos hp]
    refine (abs_sum_le_sum_abs (fun i => D (i • a)) _).trans ?_
    simpa only [card_range, nsmul_eq_mul] using
      sum_le_card_nsmul (range p) (fun i => |D (i • a)|) M (fun i _ => hD _)
  obtain ⟨H, h0, hstep⟩ := primitive_exists a ha (fun t => x - D t)
    (by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_range, hx, sub_self])
  let g (t) := B t - (H t : ZMod e)
  have hg (t) : g (t+a) = g t + (c - x) := by
    have ht := congrArg (Int.cast : ℤ → ZMod e) (hstep t)
    rw [Int.cast_sub, Int.cast_sub, he] at ht
    unfold g
    rw [show (H (t+a) : ZMod e) = _ from sub_eq_iff_eq_add.mp ht]
    ring
  let χ := AddMonoidHom.mk' g (additive_of_step a ha g (by simp [g, h0, hb]) _ hg)
  refine ⟨χ, H, h0, fun t => ?_, fun t => ?_⟩
  · change _ = B t - (B t - (H t : ZMod e))
    simp
  · rw [hstep]
    have := hD t
    simp only [abs_le] at hbound this ⊢
    omega

end RankThree
