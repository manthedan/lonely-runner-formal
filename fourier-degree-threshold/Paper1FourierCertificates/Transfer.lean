module

public import Paper1FourierCertificates.UpperAsymptotic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # From tests to clear times

Section 1.1 turns a test `P` for the radii `r` into a time at which every shifted runner is clear: if
the speeds `v` satisfy no integer relation of length at most `deg P`, then the mean of `P` along the
orbit `t ↦ t v + φ` is `∫ P > 0`, so `P` is positive somewhere on the orbit, and there
`‖vᵢ t + φᵢ‖ > rᵢ` for every `i`. This holds for real speeds, with means over `[0, T]` as `T → ∞`.
For integer speeds the mean over `[0, 1]` is already exact, which Section 5.5 uses. -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus Filter
open scoped Topology ENNReal

variable {m : ℕ}

/-! ### Characters along an orbit -/

/-- `e(x) = exp(2πix)`. -/
def ee (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  rw [ee, ee, ee, ← Complex.exp_add]; congr 1; push_cast; ring

theorem ee_zero : ee 0 = 1 := by simp [ee]

theorem norm_ee (x : ℝ) : ‖ee x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ee_neg (x : ℝ) : ee (-x) = (starRingEnd ℂ) (ee x) := by
  rw [ee, ee, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; push_cast; ring

theorem continuous_ee : Continuous ee := by unfold ee; fun_prop

theorem fourier_coe_eq_ee (n : ℤ) (x : ℝ) :
    AddCircle.fourier n (x : UnitAddCircle) = ee (n * x) := by
  rw [AddCircle.fourier_coe_apply, ee]; congr 1; push_cast; ring

/-- `∫_a^b e(λt) dt = (e(λb) - e(λa)) / (2πiλ)`. -/
theorem integral_ee {l : ℝ} (hl : l ≠ 0) (a b : ℝ) :
    ∫ t in a..b, ee (l * t) = (ee (l * b) - ee (l * a)) / (2 * Real.pi * l * Complex.I) := by
  have hc : (2 * Real.pi * l * Complex.I : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
    simp [*]
  have e (t : ℝ) : ee (l * t) = Complex.exp (2 * Real.pi * l * Complex.I * t) := by
    rw [ee]; congr 1; push_cast; ring
  simp only [e]
  exact integral_exp_mul_complex hc

theorem ee_int (n : ℤ) : ee n = 1 := by
  rw [ee, Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

/-- `∫₀¹ e(kt) dt` is `1` for `k = 0` and `0` for other integers `k`. -/
theorem integral_ee_int (k : ℤ) : ∫ t in (0 : ℝ)..1, ee (k * t) = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [ee_zero]
  · rw [integral_ee (by exact_mod_cast h)]
    simp [ee_int, ee_zero]

/-- The point `t v + φ` of the orbit, on the torus. -/
def orb (v φ : Fin m → ℝ) (t : ℝ) : UnitAddTorus (Fin m) :=
  fun i => ((v i * t + φ i : ℝ) : UnitAddCircle)

theorem continuous_orb (v φ : Fin m → ℝ) : Continuous (orb v φ) :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (by fun_prop)

theorem ee_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ee_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ee_add, ih]

/-- `e(n · (tv + φ)) = e(n · φ) e((n · v) t)`. -/
theorem char_orb (n : Fin m → ℤ) (v φ : Fin m → ℝ) (t : ℝ) :
    mFourier n (orb v φ t) = ee (∑ i, n i * φ i) * ee ((∑ i, n i * v i) * t) := by
  have h : mFourier n (orb v φ t) = ∏ i, ee (n i * (v i * t + φ i)) := by
    change ∏ i, AddCircle.fourier (n i) (orb v φ t i) = _
    exact Finset.prod_congr rfl fun i _ => fourier_coe_eq_ee _ _
  rw [h, ← ee_sum, ← ee_add]
  congr 1
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Means along an orbit -/

theorem intervalIntegrable_orb {F : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ Trig m) (v φ : Fin m → ℝ)
    (a b : ℝ) : IntervalIntegrable (fun t => F (orb v φ t)) volume a b :=
  ((continuous_of_mem hF).comp (continuous_orb v φ)).intervalIntegrable a b

/-- If the real speeds `v` satisfy no relation `n · v = 0` with `0 < |n|₁ ≤ d`, then the means over
`[0, T]` of a trigonometric polynomial of degree at most `d` along the orbit tend to its mean over
the torus. -/
theorem tendsto_orbit_mean {d : ℕ} {v : Fin m → ℝ}
    (hv : ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∑ i, n i * v i ≠ 0) (φ : Fin m → ℝ)
    {F : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ trigSpan m d) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, F (orb v φ t)) atTop
      (𝓝 (∫ x, F x ∂haar m)) := by
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, hn, rfl⟩ := h
    simp only [char_orb, intervalIntegral.integral_const_mul, integral_char]
    split_ifs with h0
    · subst h0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      simp [ee_zero, this]
    · have hl := hv n h0 hn
      set l := ∑ i, n i * v i
      have hb (T : ℝ) (hT : 0 < T) : ‖(T : ℂ)⁻¹ * (ee (∑ i, n i * φ i) *
          ∫ t in (0 : ℝ)..T, ee (l * t))‖ ≤ T⁻¹ * (2 / ‖(2 * Real.pi * l * Complex.I : ℂ)‖) := by
        rw [norm_mul, norm_mul, norm_ee, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hT, integral_ee hl, norm_div]
        gcongr
        exact (norm_sub_le _ _).trans (by rw [norm_ee, norm_ee]; norm_num)
      refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono hb) ?_
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const
        (2 / ‖(2 * Real.pi * l * Complex.I : ℂ)‖)
  | zero => simp
  | add F G hF hG h₁ h₂ =>
    have hF := trigSpan_le d hF
    have hG := trigSpan_le d hG
    have e : ∫ x, (F + G) x ∂haar m = ∫ x, F x ∂haar m + ∫ x, G x ∂haar m :=
      integral_add (integrable_of_continuous (continuous_of_mem hF))
        (integrable_of_continuous (continuous_of_mem hG))
    rw [e]
    refine (h₁.add h₂).congr fun T => ?_
    simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (intervalIntegrable_orb hF v φ _ _)
      (intervalIntegrable_orb hG v φ _ _), mul_add]
  | smul a F _ h =>
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, intervalIntegral.integral_const_mul]
    exact (h.const_mul a).congr fun T => by ring

/-- **Transfer lemma.** Let `P` be a test for the radii `r` of degree at most `d`, and let the real
speeds `v` satisfy no integer relation `n · v = 0` with `0 < |n|₁ ≤ d`. Then for all shifts `φ` there
is a time `t` with `‖vᵢ t + φᵢ‖ > rᵢ` for every `i`. -/
theorem IsTest.exists_clear {d : ℕ} {r : Fin m → ℝ} {P : UnitAddTorus (Fin m) → ℝ}
    (hP : IsTest r P) (hd : IsTrigPoly d P) {v : Fin m → ℝ}
    (hv : ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∑ i, n i * v i ≠ 0) (φ : Fin m → ℝ) :
    ∃ t : ℝ, ∀ i, r i < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖ := by
  by_contra! hno
  have hneg (t : ℝ) : P (orb v φ t) ≤ 0 := hP.nonpos _ (hno t)
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_orbit_mean hv φ hd)
  rw [integral_complex_ofReal, Complex.ofReal_re] at h
  refine absurd hP.mean_pos (not_lt.mpr (le_of_tendsto h ?_))
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [Function.comp_apply, intervalIntegral.integral_ofReal, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hT.le) ?_
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg hT.le fun t _ => neg_nonneg.mpr (hneg t)

/-- The transfer lemma for shifts `-α`: for every `α` some time has `‖vᵢ t - αᵢ‖ > rᵢ` for all
`i`. -/
theorem IsTest.exists_clear_sub {d : ℕ} {r : Fin m → ℝ} {P : UnitAddTorus (Fin m) → ℝ}
    (hP : IsTest r P) (hd : IsTrigPoly d P) {v : Fin m → ℝ}
    (hv : ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∑ i, n i * v i ≠ 0) (α : Fin m → ℝ) :
    ∃ t : ℝ, ∀ i, r i < ‖((v i * t - α i : ℝ) : UnitAddCircle)‖ := by
  simpa only [← sub_eq_add_neg] using hP.exists_clear hd hv fun i => -α i

/-- The transfer lemma in terms of `d*(m, r)`. -/
theorem exists_clear_of_dStar {r : Fin m → ℝ} {v : Fin m → ℝ}
    (hv : ∀ n : Fin m → ℤ, n ≠ 0 → (l1 n : ℕ∞) ≤ dStar m r → ∑ i, n i * v i ≠ 0)
    (hfin : dStar m r ≠ ⊤) (φ : Fin m → ℝ) :
    ∃ t : ℝ, ∀ i, r i < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖ := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin
  obtain ⟨P, hP, ht⟩ := dStar_le_iff.mp hd.symm.le
  exact ht.exists_clear hP (fun n h0 h => hv n h0 (by rw [← hd]; exact_mod_cast h)) φ

/-! ### The shortest relation of integer speeds -/

/-- Equation (1.2): `λ₁(v)`, the length `|w|₁` of the shortest nonzero `w ∈ ℤᵐ` with `w · v = 0`
(`⊤` if there is none). -/
def lambda1 (v : Fin m → ℤ) : ℕ∞ :=
  ⨅ (w : Fin m → ℤ) (_ : w ≠ 0 ∧ ∑ i, w i * v i = 0), (l1 w : ℕ∞)

theorem lt_lambda1_iff {v : Fin m → ℤ} {d : ℕ} :
    (d : ℕ∞) < lambda1 v ↔ ∀ w : Fin m → ℤ, w ≠ 0 → ∑ i, w i * v i = 0 → d < l1 w := by
  constructor
  · intro h w h0 hw
    exact_mod_cast h.trans_le (iInf₂_le w ⟨h0, hw⟩)
  · intro h
    refine lt_of_lt_of_le (b := ((d + 1 : ℕ) : ℕ∞)) (by exact_mod_cast d.lt_succ_self) ?_
    exact le_iInf₂ fun w hw => by exact_mod_cast h w hw.1 hw.2

/-- `λ₁(v) > y` for a real number `y`: every nonzero relation is longer than `y`. -/
theorem lt_lambda1_real_iff {v : Fin m → ℤ} {y : ℝ} :
    (y : EReal) < ((lambda1 v : ℝ≥0∞) : EReal) ↔
      ∀ w : Fin m → ℤ, w ≠ 0 → ∑ i, w i * v i = 0 → y < l1 w := by
  have hc (d : ℕ) : (((d : ℕ∞) : ℝ≥0∞) : EReal) = ((d : ℝ) : EReal) := by
    rw [ENat.toENNReal_coe, ENNReal.toEReal_natCast, ← EReal.coe_natCast]
  have hmono {x y : ℕ∞} (h : x ≤ y) : ((x : ℝ≥0∞) : EReal) ≤ ((y : ℝ≥0∞) : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (ENat.toENNReal_le.mpr h)
  constructor
  · intro h w h0 hw
    have := h.trans_le (hmono (iInf₂_le w ⟨h0, hw⟩))
    rw [hc] at this
    exact EReal.coe_lt_coe_iff.mp this
  · intro h
    rcases lt_or_ge y 0 with hy | hy
    · exact (EReal.coe_lt_coe_iff.mpr hy).trans_le
        (by rw [EReal.coe_zero]; exact EReal.coe_ennreal_nonneg _)
    · have h1 : ((⌊y⌋₊ + 1 : ℕ) : ℕ∞) ≤ lambda1 v := le_iInf₂ fun w hw => by
        exact_mod_cast Nat.lt_iff_add_one_le.mp ((Nat.floor_lt hy).mpr (h w hw.1 hw.2))
      refine lt_of_lt_of_le ?_ (hmono h1)
      rw [hc]
      exact EReal.coe_lt_coe_iff.mpr (by exact_mod_cast Nat.lt_floor_add_one y)

/-- Section 1.1: `‖vᵢ t + φᵢ‖ > rᵢ` for all `i` is solvable for every `φ` as soon as
`λ₁(v) > d*(m, r)`. -/
theorem exists_clear_of_dStar_lt {r : Fin m → ℝ} {v : Fin m → ℤ} (h : dStar m r < lambda1 v)
    (φ : Fin m → ℝ) : ∃ t : ℝ, ∀ i, r i < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖ := by
  refine exists_clear_of_dStar (v := fun i => (v i : ℝ)) (fun n h0 hn hs => ?_) h.ne_top φ
  exact absurd (iInf₂_le n ⟨h0, by exact_mod_cast hs⟩) (not_le.mpr (hn.trans_lt h))

/-- For integer speeds with `λ₁(v) > d` the mean over `[0, 1]` along the orbit is the mean over the
torus, for polynomials of degree at most `d`. -/
theorem orbit_mean {d : ℕ} {v : Fin m → ℤ} (hv : (d : ℕ∞) < lambda1 v) (φ : Fin m → ℝ)
    {F : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ trigSpan m d) :
    ∫ t in (0 : ℝ)..1, F (orb (fun i => v i) φ t) = ∫ x, F x ∂haar m := by
  rw [lt_lambda1_iff] at hv
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, hn, rfl⟩ := h
    have e : ∑ i, (n i : ℝ) * v i = ((∑ i, n i * v i : ℤ) : ℝ) := by push_cast; rfl
    simp only [char_orb, intervalIntegral.integral_const_mul, integral_char, e, integral_ee_int]
    by_cases h0 : n = 0
    · subst h0; simp [ee_zero]
    · rw [ite_eq_right h0, ite_eq_right, mul_zero]
      exact fun hs => absurd (hv n h0 hs) (not_lt.mpr hn)
  | zero => simp
  | add F G hF hG h₁ h₂ =>
    have hF := trigSpan_le d hF
    have hG := trigSpan_le d hG
    simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (intervalIntegrable_orb hF _ φ _ _)
      (intervalIntegrable_orb hG _ φ _ _), h₁, h₂]
    exact (integral_add (integrable_of_continuous (continuous_of_mem hF))
        (integrable_of_continuous (continuous_of_mem hG))).symm
  | smul a F _ h =>
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, intervalIntegral.integral_const_mul,
      h]

/-- `orbit_mean` for real trigonometric polynomials. -/
theorem IsTrigPoly.orbit_mean {d : ℕ} {v : Fin m → ℤ} (hv : (d : ℕ∞) < lambda1 v) (φ : Fin m → ℝ)
    {P : UnitAddTorus (Fin m) → ℝ} (hP : IsTrigPoly d P) :
    ∫ t in (0 : ℝ)..1, P (orb (fun i => v i) φ t) = ∫ x, P x ∂haar m := by
  have h := Paper1.orbit_mean hv φ hP
  rw [intervalIntegral.integral_ofReal, integral_complex_ofReal] at h
  exact_mod_cast h

/-! ### The transfer lemma and Theorem 1.1 (ii) -/

/-- The transfer lemma composed with Theorem 1.1 (ii): for all `c` and `ε > 0` there is `m₀ > 2c`
such that for `m ≥ m₀`, radii `0 ≤ rᵢ ≤ c / m` and real speeds without an integer relation of length
at most `(1 + ε) m / log m`, every shift `φ` has a time `t` with `‖vᵢ t + φᵢ‖ > rᵢ` for all `i`. -/
theorem exists_clear_asymptotic (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, 2 * c < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ c / m) →
      ∀ v : Fin m → ℝ, (∀ n : Fin m → ℤ, n ≠ 0 → (l1 n : ℝ) ≤ (1 + ε) * (m / Real.log m) →
        ∑ i, n i * v i ≠ 0) →
      ∀ φ : Fin m → ℝ, ∃ t : ℝ, ∀ i, r i < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖ := by
  obtain ⟨m₀, h₀, h⟩ := dStar_upper_asymptotic c hε
  refine ⟨m₀, h₀, fun m hm r hr v hv φ => ?_⟩
  have hd := h m hm r hr
  refine exists_clear_of_dStar (fun n h0 hn => hv n h0 ?_) (fun htop => ?_) φ
  · have h1 : (((l1 n : ℕ∞) : ℝ≥0∞) : EReal) ≤ ((dStar m r : ℝ≥0∞) : EReal) :=
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr (ENat.toENNReal_le.mpr hn)
    have h2 := h1.trans hd
    rw [ENat.toENNReal_coe, ENNReal.toEReal_natCast, ← EReal.coe_natCast] at h2
    exact EReal.coe_le_coe_iff.mp h2
  · rw [htop, ENat.toENNReal_top, EReal.coe_ennreal_top, top_le_iff] at hd
    exact EReal.coe_ne_top _ hd

end Paper1
