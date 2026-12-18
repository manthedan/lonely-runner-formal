module

public import UniformCount.ExpansionFourier
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.FieldSimp

/-! Signed residues for characters of groups killed by an arbitrary N.
Jordan's inequality converts a bound on the chord into a height bound. -/

public section
namespace UniformCount
open Finset
variable {N r : ℕ} {G : Type} [AddCommGroup G]

theorem character_exponent [NeZero N] (hN : ∀ x : G, N • x = 0)
    (ψ : AddChar G ℂ) :
    ∃ f : G →+ ZMod N, ∀ x, AddChar.zmodAddEquiv (f x) 1 = ψ x := by
  let : Module (ZMod N) G := AddCommGroup.zmodModule hN
  let g : G →+ AddChar (ZMod N) ℂ :=
    { toFun := fun x => ψ.compAddMonoidHom
        { toFun := fun t : ZMod N => t • x
          map_zero' := zero_smul _ _
          map_add' := fun t u => add_smul t u _ }
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [smul_add, AddChar.map_add_eq_mul] }
  refine ⟨AddChar.zmodAddEquiv.symm.toAddMonoidHom.comp g, ?_⟩
  intro x
  change AddChar.zmodAddEquiv (AddChar.zmodAddEquiv.symm (g x)) 1 = _
  rw [AddEquiv.apply_symm_apply]
  exact congrArg ψ (one_smul (ZMod N) x)

theorem chord_height [NeZero N] (x : ZMod N) :
    4 * (x.valMinAbs.natAbs : ℝ) ≤ N * ‖AddChar.zmodAddEquiv x 1 - 1‖ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let t := Real.pi * ((x.valMinAbs : ℝ) / N)
  have hx : AddChar.zmodAddEquiv x 1 = Complex.exp (Complex.I * ↑(2*t : ℝ)) := by
    change ((AddChar.zmod N x 1 : Circle) : ℂ) = _
    have he := AddChar.zmod_intCast N x.valMinAbs 1
    rw [ZMod.coe_valMinAbs, Int.cast_one, Int.cast_one, mul_one] at he
    rw [he, Circle.coe_exp, mul_comm Complex.I]
    unfold t
    rw [mul_assoc]
  rw [hx, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht : |t| = Real.pi * ((x.valMinAbs.natAbs : ℝ) / N) := by
    unfold t
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos hn,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hb : |t| ≤ Real.pi / 2 := by
    rw [ht, ← mul_one_div Real.pi 2]
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    rw [div_le_div_iff₀ hn (by norm_num), one_mul]
    exact_mod_cast (show x.valMinAbs.natAbs * 2 ≤ N by have := x.natAbs_valMinAbs_le; omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hb) (by norm_num : (0:ℝ) ≤ 2)) hn.le)
  rw [ht]
  apply le_of_eq
  have := Real.pi_pos
  field_simp
  ring

theorem orbit_loss [Finite G] (ψ : AddChar G ℂ) (x : G) (r : ℕ) :
    0 ≤ ∑ j ∈ range r, (1 - (ψ (j • x)).re) :=
  sum_nonneg fun _ _ => sub_nonneg.mpr ((Complex.re_le_norm _).trans (ψ.norm_apply _).le)

theorem orbit_tail [Finite G] [NeZero N] (ψ : AddChar G ℂ) (x : G)
    (y : ZMod N) (hy : AddChar.zmodAddEquiv y 1 = ψ x)
    (h : N < r * y.valMinAbs.natAbs) :
    (r : ℝ) ≤ 2 * ∑ j ∈ range r, (1 - (ψ (j • x)).re) := by
  have hc := chord_height y
  rw [hy] at hc
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hlarge : (N : ℝ) < r * (y.valMinAbs.natAbs : ℝ) := by exact_mod_cast h
  have h4 : 4 < (r : ℝ) * ‖ψ x - 1‖ := by
    apply lt_of_mul_lt_mul_left _ hn.le
    linarith only [hlarge, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg r)]
  let z := ∑ j ∈ range r, ψ (j • x)
  have hz : ‖z‖ * ‖ψ x - 1‖ ≤ 2 := by
    rw [← norm_mul]
    simp only [z, AddChar.map_nsmul_eq_pow, geom_sum_mul]
    exact (norm_sub_le ..).trans (by rw [norm_pow, ψ.norm_apply, one_pow, norm_one]; norm_num)
  have hnorm : 0 < ‖ψ x - 1‖ := pos_of_mul_pos_right (by linarith : 0 < (r : ℝ) * ‖ψ x - 1‖)
    (Nat.cast_nonneg _)
  have hsmall : 2 * ‖z‖ ≤ r := by
    apply le_of_mul_le_mul_right _ hnorm
    linarith
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← Complex.re_sum]
  change (r : ℝ) ≤ 2 * (r - z.re)
  linarith [Complex.re_le_norm z]

end UniformCount
