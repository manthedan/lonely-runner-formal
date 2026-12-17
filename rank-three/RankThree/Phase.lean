module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Conversion between characters and least residue bounds. -/
public section
namespace RankThree
open Complex Real
variable {e : ℕ} [NeZero e]

theorem character_lift {G : Type} [AddCommGroup G] (ψ : AddChar G ℂ)
    (hexp : ∀ x : G, e • x = 0) :
    ∃ χ : G →+ ZMod e, ∀ x, ZMod.stdAddChar (χ x) = ψ x := by
  have prim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod e)) e := by
    simpa using (show IsPrimitiveRoot (ZMod.stdAddChar ((1 : ℤ) : ZMod e)) e by
      rw [ZMod.stdAddChar_coe, Int.cast_one, mul_one]
      exact Complex.isPrimitiveRoot_exp e (NeZero.ne e))
  have he (x : G) : ∃ t : ZMod e, ZMod.stdAddChar t = ψ x := by
    have hpow : ψ x ^ e = 1 := by rw [← ψ.map_nsmul_eq_pow, hexp, AddChar.map_zero_eq_one]
    obtain ⟨n, _, hn⟩ := prim.eq_pow_of_pow_eq_one hpow
    exact ⟨n • (1 : ZMod e), by rwa [AddChar.map_nsmul_eq_pow]⟩
  choose f hf using he
  refine ⟨AddMonoidHom.mk' f ?_, hf⟩
  intro x y
  apply ZMod.injective_stdAddChar
  rw [AddChar.map_add_eq_mul, hf, hf, hf, AddChar.map_add_eq_mul]

private theorem std_phase (z : ℤ) :
    ZMod.stdAddChar (z : ZMod e) = Complex.exp (Complex.I * ((2*Real.pi*z/e : ℝ) : ℂ)) := by
  rw [ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

theorem phase_upper (z : ℤ) :
    ‖ZMod.stdAddChar (z : ZMod e) - 1‖ ≤ 8*|(z : ℝ)|/e := by
  rw [std_phase]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*Real.pi),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ e)]
  gcongr
  linarith [Real.pi_lt_four]

theorem phase_lower (t : ZMod e) :
    4 * |(t.valMinAbs : ℝ)| / e ≤ ‖ZMod.stdAddChar t - 1‖ := by
  let z : ℝ := t.valMinAbs
  have he : (0:ℝ) < e := by exact_mod_cast NeZero.pos e
  have hz : |z| * 2 ≤ e := by
    have h := t.valMinAbs_mem_Ioc
    have h' : |t.valMinAbs| * 2 ≤ (e : ℤ) := by
      have := h.1
      have := h.2
      rw [abs_eq_max_neg]; omega
    unfold z
    exact_mod_cast h'
  rw [← t.coe_valMinAbs, std_phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  simp only [ZMod.coe_valMinAbs]
  let x := Real.pi*z/e
  have hle : |x| ≤ Real.pi/2 := by
    unfold x
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos he, div_le_iff₀ he]
    nlinarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
  have hsin := Real.mul_le_sin (abs_nonneg x) hle
  have heq : |Real.sin (|x|)| = |Real.sin x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, Real.sin_neg, abs_neg]
  change 4 * |z| / e ≤ |2 * Real.sin (2*Real.pi*z/e/2)|
  rw [show 2*Real.pi*z/e/2 = x by unfold x; ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), ← heq]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hsin.trans (le_abs_self _)) (by norm_num : (0:ℝ) ≤ 2))
  unfold x
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos he]
  apply le_of_eq
  field_simp
  ring

end RankThree
