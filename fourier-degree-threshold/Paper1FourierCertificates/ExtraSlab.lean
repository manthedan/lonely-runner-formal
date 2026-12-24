module

public import Paper1FourierCertificates.OrbitCoef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Lemma 5.11: mass near an additional slab

For an additional speed `u`, radius `r'` and phase `φ'`, the mass `∫ T[t]² dt` over the times with
`‖ut + φ'‖ ≤ r'` is at most `(1 + o(1)) 2r' ∫ T²`. The manuscript bounds the indicator function of the
slab by a smoothed one. Here that majorant `Υ` is used directly: `Υ ≥ 0`, `Υ ≥ 1` on the slab, and the
statements bound `∫₀¹ Υ(ut + φ') |Ξ[t]|² dt`. -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus Finset

namespace Taper

variable {m : ℕ}

/-! ### The majorant of a slab -/

theorem continuous_W (Q : ℕ) : Continuous (W Q) := by
  have h : Continuous fun x : UnitAddCircle => ∑ a ∈ range Q, AddCircle.fourier (a : ℤ) x :=
    continuous_finsetSum _ fun a _ => (AddCircle.fourier (a : ℤ)).continuous
  exact (h.norm.pow 2).div_const _

theorem continuous_W_coe (Q : ℕ) : Continuous fun x : ℝ => W Q (x : UnitAddCircle) :=
  (continuous_W Q).comp (AddCircle.continuous_mk' 1)

theorem W_coe (Q : ℕ) (x : ℝ) : (W Q (x : UnitAddCircle) : ℂ) =
    ∑ a ∈ range Q, ∑ b ∈ range Q, (1 / (Q : ℂ) ^ 2) * ee (((a : ℤ) - b : ℤ) * x) := by
  rw [W_ofReal]
  simp only [fourier_coe_eq_ee]

/-- `∫ W_Q = 1 / Q` over a period. -/
theorem integral_W {Q : ℕ} (hQ : 1 ≤ Q) (a : ℝ) :
    ∫ x in a..(a + 1), W Q (x : UnitAddCircle) = 1 / Q := by
  have hp : Function.Periodic (fun x : ℝ => W Q (x : UnitAddCircle)) 1 := fun x => by
    simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  rw [hp.intervalIntegral_add_eq a 0, zero_add]
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have h : ((∫ x in (0 : ℝ)..1, W Q (x : UnitAddCircle) : ℝ) : ℂ) = ((1 / Q : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [W_coe]
    have hc (a b : ℕ) : Continuous fun x : ℝ => (1 / (Q : ℂ) ^ 2) * ee (((a : ℤ) - b : ℤ) * x) :=
      continuous_const.mul (continuous_ee.comp (by fun_prop))
    rw [intervalIntegral.integral_finsetSum fun a _ =>
      (continuous_finsetSum _ fun b _ => hc a b).intervalIntegrable _ _]
    rw [Finset.sum_congr rfl (g := fun _ => 1 / (Q : ℂ) ^ 2) fun a ha => ?_]
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; field_simp
    · rw [intervalIntegral.integral_finsetSum fun b _ => (hc a b).intervalIntegrable _ _]
      simp only [intervalIntegral.integral_const_mul, integral_ee_int]
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [ite_eq_right (by omega), mul_zero])
        fun h => absurd ha h]
      simp
  exact_mod_cast h

/-- `W_Q(x) ≤ 1 / (4 Q² x²)` for `0 < |x| ≤ 1/2`. -/
theorem W_le {Q : ℕ} (hQ : 1 ≤ Q) {x τ : ℝ} (hτ : 0 < τ) (hx : τ ≤ |x|) (hx' : |x| ≤ 1 / 2) :
    W Q (x : UnitAddCircle) ≤ 1 / (4 * Q ^ 2 * τ ^ 2) := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  set z : ℂ := AddCircle.fourier 1 (x : UnitAddCircle) with hz
  have hgeom : (∑ a ∈ range Q, AddCircle.fourier (a : ℤ) (x : UnitAddCircle)) * (z - 1) =
      z ^ Q - 1 := by
    rw [← geom_sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [hz, fourier_nsmul, mul_one]
  have hz1 : ‖z‖ = 1 := by rw [hz, fourier_coe_eq_ee, norm_ee]
  have hzx : z = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    rw [hz, fourier_coe_eq_ee, ee, mul_comm]; push_cast; ring_nf
  have hlow : 4 * τ ≤ ‖z - 1‖ := by
    rw [hzx, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_two, show 2 * Real.pi * x / 2 = Real.pi * x by ring]
    have h1 : |Real.pi * x| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
    have h2 := Real.mul_abs_le_abs_sin h1
    rw [abs_mul, abs_of_pos Real.pi_pos] at h2
    have h3 : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by
      have := Real.pi_ne_zero
      field_simp
    linarith
  have hup : ‖∑ a ∈ range Q, AddCircle.fourier (a : ℤ) (x : UnitAddCircle)‖ * (4 * τ) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left hlow (norm_nonneg _)).trans ?_
    rw [← norm_mul, hgeom]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hz1, one_pow, norm_one]; norm_num
  rw [W, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h4 := pow_le_pow_left₀ (by positivity) hup 2
  nlinarith [sq_nonneg (Q : ℝ)]

/-- The majorant `Υ` of the slab `‖y‖ ≤ ρ - τ`: the indicator function of `‖y‖ ≤ ρ`, smoothed by the
Fejér kernel `Q W_Q` and divided by `c`. -/
def slabMaj (Q : ℕ) (ρ c y : ℝ) : ℝ :=
  c⁻¹ * ∫ z in (-ρ)..ρ, Q * W Q ((y - z : ℝ) : UnitAddCircle)

/-- The coefficients of `Υ`, up to multiplicity. -/
def slabCoef (Q : ℕ) (ρ c : ℝ) (l : ℤ) : ℂ :=
  ((c⁻¹ * (Q : ℝ)⁻¹ : ℝ) : ℂ) * ∫ z in (-ρ)..ρ, ee (-(l * z))

theorem slabMaj_nonneg (Q : ℕ) {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < c) (y : ℝ) :
    0 ≤ slabMaj Q ρ c y :=
  mul_nonneg (inv_nonneg.mpr hc.le) (intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
    mul_nonneg Q.cast_nonneg (W_nonneg _ _))

theorem slabMaj_ofReal {Q : ℕ} (hQ : 1 ≤ Q) (ρ c y : ℝ) : (slabMaj Q ρ c y : ℂ) =
    ∑ a ∈ range Q, ∑ b ∈ range Q, slabCoef Q ρ c ((a : ℤ) - b) * ee (((a : ℤ) - b : ℤ) * y) := by
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hc (l : ℤ) : Continuous fun z : ℝ => ee (l * y) / Q * ee (-(l * z)) :=
    continuous_const.mul (continuous_ee.comp (by fun_prop))
  have e (z : ℝ) : ((Q * W Q ((y - z : ℝ) : UnitAddCircle) : ℝ) : ℂ) =
      ∑ a ∈ range Q, ∑ b ∈ range Q,
        ee (((a : ℤ) - b : ℤ) * y) / Q * ee (-(((a : ℤ) - b : ℤ) * z)) := by
    push_cast [W_coe]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_sub, sub_eq_add_neg, ee_add]
    field_simp
  rw [slabMaj, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun a _ =>
    (continuous_finsetSum _ fun b _ => hc _).intervalIntegrable _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [intervalIntegral.integral_finsetSum fun b _ => (hc _).intervalIntegrable _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [intervalIntegral.integral_const_mul, slabCoef]
  push_cast
  ring

theorem continuous_slabMaj {Q : ℕ} (hQ : 1 ≤ Q) (ρ c : ℝ) : Continuous (slabMaj Q ρ c) := by
  have h : slabMaj Q ρ c = fun y => (∑ a ∈ range Q, ∑ b ∈ range Q,
      slabCoef Q ρ c ((a : ℤ) - b) * ee (((a : ℤ) - b : ℤ) * y)).re := by
    ext y; rw [← slabMaj_ofReal hQ, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => continuous_finsetSum _
    fun b _ => continuous_const.mul (continuous_ee.comp (by fun_prop)))

theorem norm_slabCoef_le (Q : ℕ) {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < c) (l : ℤ) :
    ‖slabCoef Q ρ c l‖ ≤ 2 * ρ / c / Q := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -ρ) (b := ρ) (C := 1)
    (f := fun z => ee (-(l * z))) fun z _ => (norm_ee _).le
  rw [slabCoef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  rw [one_mul, sub_neg_eq_add, abs_of_nonneg (by linarith)]
  rw [div_div, div_eq_mul_inv, mul_inv]
  ring

/-- `Υ ≥ 1` on the slab `‖y‖ ≤ r'`, for `ρ = r' + τ` and `c = 1 - 1 / (4 Q τ²)`. -/
theorem one_le_slabMaj {Q : ℕ} (hQ : 1 ≤ Q) {r' τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2)
    (hc : 0 < 1 - 1 / (4 * Q * τ ^ 2)) {y : ℝ} (hy : ‖(y : UnitAddCircle)‖ ≤ r') :
    1 ≤ slabMaj Q (r' + τ) (1 - 1 / (4 * Q * τ ^ 2)) y := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  set F : ℝ → ℝ := fun x => Q * W Q (x : UnitAddCircle) with hF
  have hFc : Continuous F := continuous_const.mul (continuous_W_coe Q)
  have hF0 (x : ℝ) : 0 ≤ F x := mul_nonneg Q.cast_nonneg (W_nonneg _ _)
  have hFi (a b : ℝ) : IntervalIntegrable F volume a b := hFc.intervalIntegrable a b
  rw [UnitAddCircle.norm_eq] at hy
  set y₀ := y - round y with hy₀
  have hper (z : ℝ) : Q * W Q ((y - z : ℝ) : UnitAddCircle) = F (y₀ - z) := by
    have : ((y - z : ℝ) : UnitAddCircle) = ((y₀ - z : ℝ) : UnitAddCircle) := by
      have h : (((round y : ℤ) : ℝ) : UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff _).mpr ⟨round y, by simp⟩
      have h' : ((y - z - round y : ℝ) : UnitAddCircle) =
          ((y - z : ℝ) : UnitAddCircle) - ((round y : ℝ) : UnitAddCircle) := AddCircle.coe_sub _ _ _
      rw [hy₀, show y - (round y : ℝ) - z = y - z - round y by ring, h', h, sub_zero]
    simp only [hF, this]
  have h1 : ∫ z in (-(r' + τ))..(r' + τ), Q * W Q ((y - z : ℝ) : UnitAddCircle) =
      ∫ x in (y₀ - (r' + τ))..(y₀ + (r' + τ)), F x := by
    simp only [hper]
    rw [intervalIntegral.integral_comp_sub_left F y₀, sub_neg_eq_add]
  have hy1 := (abs_le.mp hy)
  have h2 : ∫ x in (-τ)..τ, F x ≤ ∫ x in (y₀ - (r' + τ))..(y₀ + (r' + τ)), F x :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall hF0) (hFi _ _)
  have hone : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), F x = 1 := by
    have := integral_W hQ (-(1 / 2))
    rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num] at this
    simp only [hF]
    rw [intervalIntegral.integral_const_mul, this]
    field_simp
  have hsplit : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), F x = (∫ x in (-(1 / 2) : ℝ)..(-τ), F x) +
      (∫ x in (-τ)..τ, F x) + ∫ x in τ..(1 / 2 : ℝ), F x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFi _ _) (hFi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hFi _ _) (hFi _ _)]
  have hbd (x : ℝ) (h : τ ≤ |x|) (h' : |x| ≤ 1 / 2) : F x ≤ 1 / (4 * Q * τ ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (W_le hQ hτ h h') hQ0.le).trans (le_of_eq ?_)
    field_simp
  have hE : 0 ≤ 1 / (4 * (Q : ℝ) * τ ^ 2) := by positivity
  have h3 : ∫ x in (-(1 / 2) : ℝ)..(-τ), F x ≤ (1 / 2 - τ) * (1 / (4 * Q * τ ^ 2)) := by
    refine (intervalIntegral.integral_mono_on (by linarith) (hFi _ _)
      (intervalIntegrable_const (c := 1 / (4 * Q * τ ^ 2))) fun x hx => hbd x ?_ ?_).trans ?_
    · rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
    · rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1]
    · rw [intervalIntegral.integral_const, smul_eq_mul]; exact le_of_eq (by ring)
  have h4 : ∫ x in τ..(1 / 2 : ℝ), F x ≤ (1 / 2 - τ) * (1 / (4 * Q * τ ^ 2)) := by
    refine (intervalIntegral.integral_mono_on (by linarith) (hFi _ _)
      (intervalIntegrable_const (c := 1 / (4 * Q * τ ^ 2))) fun x hx => hbd x ?_ ?_).trans ?_
    · rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1
    · rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.2
    · rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [slabMaj, h1, ← div_eq_inv_mul, one_le_div hc]
  nlinarith

/-! ### Lemma 5.11 (i) -/

/-- **Lemma 5.11 (i)** in terms of the coefficients of `|Ξ|²` along the orbit: if they are at most `E`
at the frequencies `qu` with `0 < |q| < Q` and at most `A` at `0`, then
`∫₀¹ Υ(ut + φ') G(t) dt ≤ 𝒦 (A + Q E)` with `𝒦 = 2ρ / c`. -/
theorem integral_slabMaj_mul_le {Q : ℕ} (hQ : 1 ≤ Q) {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < c)
    {G : ℝ → ℝ} (hG : Continuous G) (u : ℤ) (φ' : ℝ) {A E : ℝ} (hE : 0 ≤ E)
    (h0 : ‖∫ t in (0 : ℝ)..1, (G t : ℂ) * ee (-((0 : ℤ) * t))‖ ≤ A)
    (h1 : ∀ q : ℤ, q ≠ 0 → q.natAbs ≤ Q →
      ‖∫ t in (0 : ℝ)..1, (G t : ℂ) * ee (-((q * u : ℤ) * t))‖ ≤ E) :
    ∫ t in (0 : ℝ)..1, slabMaj Q ρ c (u * t + φ') * G t ≤ 2 * ρ / c * (A + Q * E) := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hA : 0 ≤ A := (norm_nonneg _).trans h0
  set 𝒦 := 2 * ρ / c with h𝒦
  have h𝒦0 : 0 ≤ 𝒦 := by positivity
  have hcont (l : ℤ) : Continuous fun t : ℝ => slabCoef Q ρ c l * ee (l * φ') *
      ((G t : ℂ) * ee (-(((-l) * u : ℤ) * t))) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp hG).mul (continuous_ee.comp (by fun_prop)))
  have e (t : ℝ) : ((slabMaj Q ρ c (u * t + φ') * G t : ℝ) : ℂ) =
      ∑ a ∈ range Q, ∑ b ∈ range Q, slabCoef Q ρ c ((a : ℤ) - b) * ee (((a : ℤ) - b : ℤ) * φ') *
        ((G t : ℂ) * ee (-(((-((a : ℤ) - b)) * u : ℤ) * t))) := by
    rw [Complex.ofReal_mul, slabMaj_ofReal hQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h : ee (((a : ℤ) - b : ℤ) * (u * t + φ')) =
        ee (((a : ℤ) - b : ℤ) * φ') * ee (-(((-((a : ℤ) - b)) * u : ℤ) * t)) := by
      rw [← ee_add]; congr 1; push_cast; ring
    rw [h]; ring
  have hint : ((∫ t in (0 : ℝ)..1, slabMaj Q ρ c (u * t + φ') * G t : ℝ) : ℂ) =
      ∑ a ∈ range Q, ∑ b ∈ range Q, slabCoef Q ρ c ((a : ℤ) - b) * ee (((a : ℤ) - b : ℤ) * φ') *
        ∫ t in (0 : ℝ)..1, (G t : ℂ) * ee (-(((-((a : ℤ) - b)) * u : ℤ) * t)) := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [e]
    rw [intervalIntegral.integral_finsetSum fun a _ =>
      (continuous_finsetSum _ fun b _ => hcont _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_finsetSum fun b _ => (hcont _).intervalIntegrable _ _]
    simp only [intervalIntegral.integral_const_mul]
  have hterm (a : ℕ) (ha : a ∈ range Q) (b : ℕ) (hb : b ∈ range Q) :
      ‖slabCoef Q ρ c ((a : ℤ) - b) * ee (((a : ℤ) - b : ℤ) * φ') *
        ∫ t in (0 : ℝ)..1, (G t : ℂ) * ee (-(((-((a : ℤ) - b)) * u : ℤ) * t))‖ ≤
          𝒦 / Q * ((if b = a then A else 0) + E) := by
    rw [Finset.mem_range] at ha hb
    rw [norm_mul, norm_mul, norm_ee, mul_one]
    refine mul_le_mul (norm_slabCoef_le Q hρ hc _) ?_ (norm_nonneg _) (by positivity)
    split_ifs with h
    · subst h
      rw [sub_self, neg_zero, zero_mul]
      exact h0.trans (by linarith)
    · rw [zero_add]
      exact h1 _ (by omega) (by omega)
  calc ∫ t in (0 : ℝ)..1, slabMaj Q ρ c (u * t + φ') * G t
      ≤ ‖((∫ t in (0 : ℝ)..1, slabMaj Q ρ c (u * t + φ') * G t : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]; exact Real.le_norm_self _
    _ ≤ ∑ a ∈ range Q, ∑ b ∈ range Q, 𝒦 / Q * ((if b = a then A else 0) + E) := by
        rw [hint]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => hterm a ha b hb)
    _ = 𝒦 * (A + Q * E) := by
        rw [Finset.sum_congr rfl (g := fun _ => 𝒦 / Q * (A + Q * E)) fun a ha => ?_]
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
        · rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left ha,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Taper

end Paper1
