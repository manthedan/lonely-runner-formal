module

public import Gain55.Kernels

@[expose] public section

/-!
The counting bounds (36) of §9 and the normalized integrals of the rows in (3).

For a fixed parameter b the displacements allowed in (3) form an interval of length
min(2y, x(a + r b)). Tonelli's theorem bounds any sampling of a row by counting in these
intervals, for the three weighted grids and for Lebesgue measure. The parameters b up to
F(t)/α are charged by the second length and the others by 2y, so that each threshold t
gives one bound affine in x/y. The threshold t = 2 is the first bound of (36).
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace LonelyRunner.Gain55

variable {F : ℝ → ℝ} {α r x y c δ : ℝ}

/-! ### The moment below a threshold -/

/-- The integral of T_* = (a + r b)/2, times α, over the parameters b ≤ F(t)/α. -/
def extMoment (F : ℝ → ℝ) (α r t : ℝ) : ℝ :=
  (t * F t - (∫ s in (0:ℝ)..t, F s) + r * F t^2/(2*α))/2

/-- The number m_F of §9. -/
def extMean (F : ℝ → ℝ) (α r : ℝ) : ℝ := α*(1+r/4) - (1/2)*∫ t in (0:ℝ)..2, F t

/-- The generalized inverse, held constant past b = 1. -/
def extInv (F : ℝ → ℝ) (α b : ℝ) : ℝ := pairingInv F α (min b 1)

theorem extMoment_two (hF : QuadProfile F α) (ha : 0 < α) : extMoment F α r 2 = extMean F α r := by
  have := ha.ne'
  rw [extMoment, extMean, hF.top 2 le_rfl]
  field_simp
  ring

theorem extInv_eq {b : ℝ} (hb : b ≤ 1) : extInv F α b = pairingInv F α b := by
  rw [extInv, min_eq_left hb]

theorem extInv_mono (hF : PairingProfile F α) : Monotone (extInv F α) := by
  intro b c h
  refine csInf_le_csInf ⟨0, fun t ht => ht.1.1⟩ ?_ fun t ht => ⟨ht.1, ?_⟩
  · refine ⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [hF.right 2 le_rfl]
    exact mul_le_of_le_one_right hF.pos.le (min_le_right _ _)
  · exact (mul_le_mul_of_nonneg_left (min_le_min h le_rfl) hF.pos.le).trans ht.2

theorem extInv_inverse (hF : PairingProfile F α) : PairingInverse F (extInv F α) α :=
  ⟨fun b hb => extInv_eq hb.2 ▸ hF.inverse.maps b hb,
    fun b hb => extInv_eq hb.2 ▸ hF.inverse.eq b hb⟩

/-- Below the inverse the profile is below the level. -/
private theorem below_inv {b t : ℝ} (hF : PairingProfile F α) (hb : b ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t)
    (h : t < extInv F α b) : F t < α*b := by
  by_contra! hc
  rw [extInv_eq hb.2] at h
  have h2 : t ≤ 2 := h.le.trans (hF.inverse.maps b hb).2
  have h3 : pairingInv F α b ≤ t := csInf_le ⟨0, fun t ht => ht.1.1⟩ ⟨⟨ht, h2⟩, hc⟩
  exact absurd h3 (not_le.mpr h)

/-- The area under the inverse up to the level F(t). -/
private theorem inv_area (hF : PairingProfile F α) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) :
    α * (∫ b in (0:ℝ)..F t/α, extInv F α b) ≤ t * F t - ∫ s in (0:ℝ)..t, F s := by
  have ha := hF.pos
  set u := F t/α with hu
  have hu0 : 0 ≤ u := div_nonneg (hF.range t).1 ha.le
  have hu1 : u ≤ 1 := (div_le_one ha).mpr (hF.range t).2
  have hq := extInv_mono hF
  have hq0 (b : ℝ) (hb : b ∈ Icc (0:ℝ) u) : 0 ≤ extInv F α b :=
    ((extInv_inverse hF).maps b ⟨hb.1, hb.2.trans hu1⟩).1
  let E : Set (ℝ × ℝ) := {z | z.2 ∈ Icc (0:ℝ) u ∧ 0 ≤ z.1 ∧ z.1 < extInv F α z.2}
  have hE : MeasurableSet E := by
    change MeasurableSet (Prod.snd ⁻¹' Icc (0:ℝ) u ∩
      ({z : ℝ × ℝ | 0 ≤ z.1} ∩ {z : ℝ × ℝ | z.1 < extInv F α z.2}))
    refine (measurable_snd measurableSet_Icc).inter (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_le measurable_const measurable_fst
    · exact measurableSet_lt measurable_fst (hq.measurable.comp measurable_snd)
  have hswap := (Measure.prod_apply (μ := volume) (ν := volume) hE).symm.trans
    (Measure.prod_apply_symm hE)
  have hright : ∫⁻ b, volume ((fun s => (s, b)) ⁻¹' E) =
      ENNReal.ofReal (∫ b in (0:ℝ)..u, extInv F α b) := by
    rw [intervalIntegral.integral_of_le hu0, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal (hq.monotoneOn _ |>.integrableOn_isCompact isCompact_Icc)
        ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hq0)),
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun b => ?_
    by_cases hb : b ∈ Icc (0:ℝ) u
    · rw [indicator_of_mem hb, ← sub_zero (extInv F α b), ← Real.volume_Ico]
      congr 1
      ext s
      simp [E, hb.1, hb.2]
    · rw [indicator_of_notMem hb, ← measure_empty (μ := (volume : Measure ℝ))]
      congr 1
      ext s
      simp only [E, mem_preimage, mem_ofPred_eq, hb, false_and, mem_empty_iff_false]
  have hcont : Continuous fun s => u - F s/α := continuous_const.sub (hF.cont.div_const α)
  have hleft : ∫⁻ s, volume (Prod.mk s ⁻¹' E) ≤
      ENNReal.ofReal (∫ s in (0:ℝ)..t, (u - F s/α)) := by
    rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc
        ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun s hs =>
          sub_nonneg.mpr (div_le_div_of_nonneg_right (hF.mono hs.2) ha.le))),
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ Icc (0:ℝ) t
    · rw [indicator_of_mem hs, ← Real.volume_Icc]
      refine measure_mono fun b hb => ?_
      obtain ⟨hb, h0, h1⟩ := hb
      have := below_inv hF ⟨hb.1, hb.2.trans hu1⟩ h0 h1
      exact ⟨(div_le_iff₀ ha).mpr (by linarith), hb.2⟩
    · rw [indicator_of_notMem hs, nonpos_iff_eq_zero, ← measure_empty (μ := (volume : Measure ℝ))]
      congr 1
      ext b
      simp only [E, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hb, h0, h1⟩
      have h2 := below_inv hF ⟨hb.1, hb.2.trans hu1⟩ h0 h1
      refine hs ⟨h0, ?_⟩
      by_contra! h3
      have h4 : α*b ≤ F t := by
        have := (le_div_iff₀ ha).mp hb.2
        linarith
      exact absurd (hF.mono h3.le) (not_le.mpr (h2.trans_le h4))
  have hi : 0 ≤ ∫ s in (0:ℝ)..t, (u - F s/α) := intervalIntegral.integral_nonneg ht.1 fun s hs =>
    sub_nonneg.mpr (div_le_div_of_nonneg_right (hF.mono hs.2) ha.le)
  have h := (ENNReal.ofReal_le_ofReal_iff hi).mp (hright ▸ hswap ▸ hleft)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hF.cont.div_const α).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_div, sub_zero, smul_eq_mul] at h
  calc α * (∫ b in (0:ℝ)..u, extInv F α b) ≤ α * (t*u - (∫ s in (0:ℝ)..t, F s)/α) :=
        mul_le_mul_of_nonneg_left h ha.le
    _ = _ := by rw [hu]; field_simp

/-! ### The normalized integral -/

/-- The normalized integral I_F(x,y) of §9 at the ratio s = x/y, as α 𝔼 min(1, s T_*). -/
def extIntegral (F : ℝ → ℝ) (α r s : ℝ) : ℝ :=
  α * ∫ b in (0:ℝ)..1, min 1 (s * ((pairingInv F α b + r*b)/2))

/-- The variable T_* with the inverse held constant past one. -/
private def extT (F : ℝ → ℝ) (α r b : ℝ) : ℝ := (extInv F α b + r*b)/2

private theorem extT_mono (hF : PairingProfile F α) (hr : 0 ≤ r) : Monotone (extT F α r) := by
  intro b c h
  exact div_le_div_of_nonneg_right
    (add_le_add (extInv_mono hF h) (mul_le_mul_of_nonneg_left h hr)) zero_le_two

private theorem extT_nonneg (hF : PairingProfile F α) (hr : 0 ≤ r) {b : ℝ}
    (hb : b ∈ Icc (0:ℝ) 1) : 0 ≤ extT F α r b :=
  div_nonneg (add_nonneg ((extInv_inverse hF).maps b hb).1 (mul_nonneg hr hb.1)) zero_le_two

private theorem extIntegral_eq (F : ℝ → ℝ) (α r s : ℝ) :
    extIntegral F α r s = α * ∫ b in (0:ℝ)..1, min 1 (s * extT F α r b) := by
  rw [extIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun b hb => ?_
  rw [uIcc_of_le zero_le_one] at hb
  simp only [extT, extInv_eq hb.2]

private theorem clip_mono (hF : PairingProfile F α) (hr : 0 ≤ r) {s : ℝ} (hs : 0 ≤ s) :
    Monotone fun b => min 1 (s * extT F α r b) := fun _ _ h =>
  min_le_min le_rfl (mul_le_mul_of_nonneg_left (extT_mono hF hr h) hs)

/-- Splitting the parameters at a threshold t of the profile gives a bound affine in x/y. -/
theorem extIntegral_le (hF : PairingProfile F α) (hr : 0 ≤ r) {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ∈ Icc (0:ℝ) 2) : extIntegral F α r s ≤ (α - F t) + s * extMoment F α r t := by
  have ha := hF.pos
  set u := F t/α with hu
  have hu0 : 0 ≤ u := div_nonneg (hF.range t).1 ha.le
  have hu1 : u ≤ 1 := (div_le_one ha).mpr (hF.range t).2
  have hau : α*u = F t := by rw [hu]; field_simp
  have hi (a b : ℝ) := (clip_mono hF hr hs).intervalIntegrable (μ := volume) (a := a) (b := b)
  have hqi (a b : ℝ) := (extInv_mono hF).intervalIntegrable (μ := volume) (a := a) (b := b)
  have h1 : ∫ b in (0:ℝ)..u, min 1 (s * extT F α r b) ≤ ∫ b in (0:ℝ)..u, s * extT F α r b :=
    intervalIntegral.integral_mono_on hu0 (hi _ _)
      (((extT_mono hF hr).const_mul hs).intervalIntegrable) fun b _ => min_le_right _ _
  have h2 : ∫ b in u..1, min 1 (s * extT F α r b) ≤ ∫ _ in u..1, (1:ℝ) :=
    intervalIntegral.integral_mono_on hu1 (hi _ _) intervalIntegrable_const
      fun b _ => min_le_left _ _
  have h3 : ∫ b in (0:ℝ)..u, s * extT F α r b =
      s * ((∫ b in (0:ℝ)..u, extInv F α b) + r*u^2/2)/2 := by
    simp only [extT]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_add (hqi _ _)
        ((by fun_prop : Continuous fun b : ℝ => r*b).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  rw [h3] at h1
  rw [extIntegral_eq, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u 1)]
  calc α * _ ≤ α * (s * ((∫ b in (0:ℝ)..u, extInv F α b) + r*u^2/2)/2 + (1 - u)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha.le
    _ = (α - F t) + s * (α * (∫ b in (0:ℝ)..u, extInv F α b) + r*(α*u)*u/2)/2 := by
        rw [← hau]; ring
    _ ≤ (α - F t) + s * ((t * F t - ∫ s in (0:ℝ)..t, F s) + r*(α*u)*u/2)/2 := by
        have := inv_area hF ht
        gcongr
    _ = _ := by rw [hau, hu, extMoment]; field_simp

/-! ### Tonelli's theorem for a row -/

/-- The displacements allowed at the parameter b. -/
private def slice (q : ℝ → ℝ) (r x y b : ℝ) : Set ℝ :=
  {z | pairingOutside x (q b) ∈ Icc (z-y) (z+y) ∧ pairingInside r x b ∉ Icc (z-y) (z+y)}

/-- Tonelli's theorem for the parameters in [0,1] and the displacements under any measure. -/
private theorem tonelli {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) (μ : Measure ℝ) [SFinite μ] :
    ∫⁻ z, volume {b ∈ Icc (0:ℝ) 1 | (z, b) ∈ P} ∂μ =
      ∫⁻ b in Icc (0:ℝ) 1, μ {z | (z, b) ∈ P} := by
  have hE := (measurable_snd (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter hP
  refine ((Measure.prod_apply (μ := μ) (ν := volume) hE).symm.trans
    (Measure.prod_apply_symm hE)).trans ?_
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun b => ?_
  by_cases hb : b ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem hb]
    congr 1
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, hb, true_and]
  · rw [indicator_of_notMem hb, ← measure_empty (μ := μ)]
    congr 1
    ext z
    simp only [mem_preimage, mem_inter_iff, hb, false_and, mem_empty_iff_false]

private theorem window_meas {f : ℝ → ℝ} (hf : Measurable f) (y : ℝ) :
    MeasurableSet {w : ℝ × ℝ | f w.2 ∈ Icc (w.1-y) (w.1+y)} :=
  (measurableSet_le (measurable_fst.sub_const y) (hf.comp measurable_snd)).inter
    (measurableSet_le (hf.comp measurable_snd) (measurable_fst.add_const y))

private theorem slice_between (hF : PairingProfile F α) (hx : 0 < x) (hr : 0 ≤ r) {b : ℝ}
    (hb : b ∈ Icc (0:ℝ) 1) :
    Ioc (max (x*(1-r*b)+y) (x*(1+extInv F α b)-y)) (x*(1+extInv F α b)+y) ⊆
        slice (extInv F α) r x y b ∧
      slice (extInv F α) r x y b ⊆
        Icc (max (x*(1-r*b)+y) (x*(1+extInv F α b)-y)) (x*(1+extInv F α b)+y) := by
  have ha := ((extInv_inverse hF).maps b hb).1
  constructor
  · rintro z ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := max_lt_iff.mp h1
    refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
    · unfold pairingOutside; linarith
    · unfold pairingOutside; linarith
    · have := h.1
      unfold pairingInside at this
      linarith
  · rintro z ⟨h1, h2⟩
    have h3 := pairing_partner_right
      (pairing_inside_le_outside hx ha (mul_nonneg hr hb.1)) h1 h2
    unfold pairingInside at h3
    unfold pairingOutside at h1
    exact ⟨max_le (by linarith) (by linarith [h1.2]), by linarith [h1.1]⟩

private theorem slice_length (x y r a b : ℝ) :
    x*(1+a)+y - max (x*(1-r*b)+y) (x*(1+a)-y) = 2 * min y (x * ((a + r*b)/2)) := by
  rcases le_total y (x * ((a + r*b)/2)) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

private theorem row_layer (hF : PairingProfile F α) (hx : 0 < x) (hr : 0 < r)
    (μ : Measure ℝ) [SFinite μ] :
    ∫⁻ z, ENNReal.ofReal (pairingH F α r x y z) ∂μ =
      ENNReal.ofReal (α*x) * ∫⁻ b in Icc (0:ℝ) 1, μ (slice (extInv F α) r x y b) := by
  have hax : 0 < α*x := mul_pos hF.pos hx
  have h1 := window_meas (((extInv_mono hF).measurable.const_add 1).const_mul x) y
  have h2 := window_meas (((measurable_id.const_mul r).const_sub 1).const_mul x) y
  refine Eq.trans ?_ (congrArg _ (tonelli (h1.inter h2.compl) μ))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  refine Eq.trans ?_ (congrArg _ (pairing_volume hF (extInv_inverse hF) hx hr).symm)
  rw [← ENNReal.ofReal_mul hax.le, mul_div_cancel₀ _ hax.ne']

private theorem clip_scale (hy : 0 < y) (T : ℝ) : y * min 1 (x/y*T) = min y (x*T) := by
  rw [mul_min_of_nonneg _ _ hy.le, mul_one]
  congr 1
  field_simp

private theorem clip_lintegral (hF : PairingProfile F α) (hr : 0 < r) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 ≤ c) : ENNReal.ofReal (α*x) *
      ∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (min y (x * extT F α r b) + c) =
      ENNReal.ofReal (x*y*(extIntegral F α r (x/y) + c*α/y)) := by
  have hm : Monotone fun b => min y (x * extT F α r b) + c := fun _ _ h =>
    add_le_add (min_le_min le_rfl (mul_le_mul_of_nonneg_left (extT_mono hF hr.le h) hx.le)) le_rfl
  have hcl := clip_mono hF hr.le (div_nonneg hx.le hy.le)
  rw [← ofReal_integral_eq_lintegral_ofReal
      (hm.monotoneOn _ |>.integrableOn_isCompact isCompact_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun b hb =>
        add_nonneg (le_min hy.le (mul_nonneg hx.le (extT_nonneg hF hr.le hb))) hc)),
    ← ENNReal.ofReal_mul (mul_pos hF.pos hx).le, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, extIntegral_eq]
  congr 1
  simp_rw [← clip_scale hy]
  rw [intervalIntegral.integral_add (hcl.intervalIntegrable.const_mul y) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, one_mul]
  field_simp

/-- Sampling a row with any measure charging an interval of length 2l at most l + c. -/
theorem ext_row_measure (hF : PairingProfile F α) (hr : 0 < r) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 ≤ c) (μ : Measure ℝ) [SFinite μ]
    (hμ : ∀ a b, a ≤ b → μ (Icc a b) ≤ ENNReal.ofReal ((b-a)/2 + c)) :
    ∫⁻ z, ENNReal.ofReal (pairingH F α r x y z) ∂μ ≤
      ENNReal.ofReal (x*y*(extIntegral F α r (x/y) + c*α/y)) := by
  rw [row_layer hF hx hr, ← clip_lintegral hF hr hx hy hc]
  refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Icc fun b hb => ?_) zero_le
  have hlen := slice_length x y r (extInv F α b) b
  have h0 : 0 ≤ min y (x * extT F α r b) :=
    le_min hy.le (mul_nonneg hx.le (extT_nonneg hF hr.le hb))
  unfold extT at h0 ⊢
  refine (measure_mono (slice_between hF hx hr.le hb).2).trans
    ((hμ _ _ (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [hlen]
  linarith

/-- The normalized integral of an ordinary or rightward row is α 𝔼 min(1, (x/y) T_*). -/
theorem ext_integral_row (hF : QuadProfile F α) (ha : 0 < α) (hr : 0 < r) (hx : 0 < x)
    (hy : 0 < y) : (2*x*y)⁻¹ * ∫ z, pairingH F α r x y z = extIntegral F α r (x/y) := by
  have hP := hF.pairing ha
  have hcont : Continuous (pairingH F α r x y) := (quad_ordinary_row hF hr hx hy).1.choose_spec.1
  have hI : 0 ≤ extIntegral F α r (x/y) := by
    rw [extIntegral_eq]
    exact mul_nonneg ha.le (intervalIntegral.integral_nonneg zero_le_one fun b hb =>
      le_min zero_le_one (mul_nonneg (div_nonneg hx.le hy.le) (extT_nonneg hP hr.le hb)))
  have h : ∫⁻ z, ENNReal.ofReal (pairingH F α r x y z) =
      ENNReal.ofReal (2*x*y*extIntegral F α r (x/y)) := by
    have e : ∫⁻ b in Icc (0:ℝ) 1, volume (slice (extInv F α) r x y b) =
        ENNReal.ofReal 2 * ∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (min y (x * extT F α r b) + 0) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Icc fun b hb => ?_
      obtain ⟨h1, h2⟩ := slice_between (y := y) hP hx hr.le hb
      rw [← ENNReal.ofReal_mul zero_le_two, add_zero, extT, ← slice_length x y r]
      exact le_antisymm ((measure_mono h2).trans Real.volume_Icc.le)
        (Real.volume_Ioc.ge.trans (measure_mono h1))
    rw [row_layer hP hx hr, e, mul_left_comm, clip_lintegral hP hr hx hy le_rfl,
      ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => pairingH_nonneg hx)
    hcont.aestronglyMeasurable, h, ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- The normalized integral of a plus row is α. -/
theorem ext_integral_plus (hF : QuadProfile F α) (ha : 0 < α) (hx : 0 < x) (hy : 0 < y) :
    (2*x*y)⁻¹ * ∫ z, pairingHPlus F x y z = α := by
  have hP := hF.pairing ha
  have hcont : Continuous (pairingHPlus F x y) := (quad_plus_row hF hx hy.le).1.choose_spec.1
  have hax : 0 < α*x := mul_pos ha hx
  have h : ∫⁻ z, ENNReal.ofReal (pairingHPlus F x y z) = ENNReal.ofReal (α*x*(2*y)) := by
    have hm := window_meas (((extInv_mono hP).measurable.const_add 1).const_mul x) y
    have h1 : ∫⁻ z, ENNReal.ofReal (pairingHPlus F x y z) =
        ENNReal.ofReal (α*x) * ∫⁻ z, volume (pairingAllowedPlus (extInv F α) x y z) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z => ?_
      rw [pairing_volume_plus hP (extInv_inverse hP) hx, ← ENNReal.ofReal_mul hax.le,
        mul_div_cancel₀ _ hax.ne']
    have h2 : ∫⁻ b in Icc (0:ℝ) 1, volume {z | pairingOutside x (extInv F α b) ∈ Icc (z-y) (z+y)} =
        ENNReal.ofReal (2*y) := by
      have e (b : ℝ) : volume {z | pairingOutside x (extInv F α b) ∈ Icc (z-y) (z+y)} =
          ENNReal.ofReal (2*y) := by
        rw [show 2*y = (pairingOutside x (extInv F α b) + y) - (pairingOutside x (extInv F α b) - y)
          by ring, ← Real.volume_Icc]
        congr 1
        ext z
        simp only [mem_ofPred_eq, mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      simp only [e, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, mul_one]
    rw [h1, ENNReal.ofReal_mul hax.le, ← h2]
    exact congrArg _ (tonelli hm volume)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => pairingHPlus_nonneg hx) hcont.aestronglyMeasurable, h,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-! ### The three grids -/

/-- Nonnegative weights on the positive integers whose total up to m lies between m + 1 + l and
m + l + δ for some l. In an interval of length a in index units the weighted count is then at
most a + δ. -/
def ExtGrid (w : ℤ → ℝ) (δ : ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ ∃ l : ℝ, ∀ m : ℕ, m + 1 + l ≤ ∑ j ∈ Finset.range m, w ((j:ℤ)+1) ∧
    ∑ j ∈ Finset.range m, w ((j:ℤ)+1) ≤ m + l + δ

theorem ExtGrid.pos {w : ℤ → ℝ} (hw : ExtGrid w δ) : 1 ≤ δ := by
  obtain ⟨l, h⟩ := hw.2
  have := h 0
  simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero] at this
  linarith [this.1, this.2]

/-- All integers have δ_g = 1. -/
theorem extGrid_full : ExtGrid (fun _ => 1) 1 :=
  ⟨fun _ => zero_le_one, -1, fun m => by simp⟩

private theorem count_multiples (p m : ℕ) :
    ∑ j ∈ Finset.range m, (if (p:ℤ) ∣ (j:ℤ)+1 then (1:ℝ) else 0) = (m/p : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_div]
    have : (p:ℤ) ∣ (m:ℤ)+1 ↔ p ∣ m+1 := by exact_mod_cast Int.natCast_dvd_natCast
    simp only [this]
    split_ifs <;> push_cast <;> ring

/-- Multiples of p with weight p have δ_g = p. -/
theorem extGrid_multiples {p : ℕ} (hp : 0 < p) :
    ExtGrid (fun j => if (p:ℤ) ∣ j then (p:ℝ) else 0) p := by
  refine ⟨fun j => by dsimp only; split_ifs <;> positivity, -p, fun m => ?_⟩
  have e : ∑ j ∈ Finset.range m, (if (p:ℤ) ∣ (j:ℤ)+1 then (p:ℝ) else 0) = p * (m/p : ℕ) := by
    rw [← count_multiples p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have h1 : ((p * (m/p) : ℕ):ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m p
  have h2 : (m:ℝ) + 1 ≤ ((p * (m/p) + p : ℕ):ℝ) := by exact_mod_cast Nat.lt_mul_div_succ m hp
  push_cast at h1 h2
  rw [e]
  constructor <;> linarith

/-- Nonmultiples of p with weight p/(p-1) have δ_g = 2. -/
theorem extGrid_nonmultiples {p : ℕ} (hp : 2 ≤ p) :
    ExtGrid (fun j => if (p:ℤ) ∣ j then 0 else (p:ℝ)/((p:ℝ)-1)) 2 := by
  have hp1 : (0:ℝ) < p - 1 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  refine ⟨fun j => by dsimp only; split_ifs <;> positivity, -1, fun m => ?_⟩
  have e : ∑ j ∈ Finset.range m, (if (p:ℤ) ∣ (j:ℤ)+1 then 0 else (p:ℝ)/((p:ℝ)-1)) =
      p/(p-1) * (m - (m/p : ℕ)) := by
    rw [← count_multiples p, mul_sub, Finset.mul_sum, mul_comm _ (m:ℝ),
      ← nsmul_eq_mul, ← Finset.card_range m, ← Finset.sum_const, Finset.card_range,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have h1 : ((p * (m/p) : ℕ):ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m p
  have h2 : (m:ℝ) + 1 ≤ ((p * (m/p) + p : ℕ):ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ m (by omega)
  push_cast at h1 h2
  have e2 : (p:ℝ)/(p-1) * (m - (m/p : ℕ)) = m + (m - p * (m/p : ℕ))/(p-1) := by
    field_simp
    ring
  rw [e, e2]
  have h3 : 0 ≤ ((m:ℝ) - p * (m/p : ℕ))/(p-1) := div_nonneg (by linarith) hp1.le
  have h4 : ((m:ℝ) - p * (m/p : ℕ))/(p-1) ≤ 1 := (div_le_one hp1).mpr (by linarith)
  constructor <;> linarith

/-- The weighted grid of the even integers 2, 4, .... -/
private def gridMeasure (w : ℤ → ℝ) : Measure ℝ :=
  Measure.sum fun j : ℕ => ENNReal.ofReal (w ((j:ℤ)+1)) • Measure.dirac (2*((j:ℝ)+1))

private instance (w : ℤ → ℝ) : SFinite (gridMeasure w) := by
  unfold gridMeasure
  infer_instance

private theorem grid_count {w : ℤ → ℝ} (hw : ExtGrid w δ) {a b : ℝ} (hab : a ≤ b) :
    gridMeasure w (Icc a b) ≤ ENNReal.ofReal ((b-a)/2 + δ) := by
  obtain ⟨hw0, l, hl⟩ := hw
  let M := ⌊b/2⌋₊
  let m := ⌈a/2⌉₊ - 1
  have key (j : ℕ) (hj : 2*((j:ℝ)+1) ∈ Icc a b) : j ∈ Finset.Ico m M := by
    rw [Finset.mem_Ico]
    constructor
    · have : ⌈a/2⌉₊ ≤ j+1 := Nat.ceil_le.mpr (by push_cast; linarith [hj.1])
      omega
    · exact Nat.succ_le_iff.mp (Nat.le_floor (by push_cast; linarith [hj.2]))
  have hsum : gridMeasure w (Icc a b) ≤
      ∑ j ∈ Finset.Ico m M, ENNReal.ofReal (w ((j:ℤ)+1)) := by
    rw [gridMeasure, Measure.sum_apply _ measurableSet_Icc, tsum_eq_sum (s := Finset.Ico m M)]
    · refine Finset.sum_le_sum fun j _ => ?_
      rw [smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_right zero_le prob_le_one
    · intro j hj
      rw [smul_apply, Measure.dirac_apply' _ measurableSet_Icc,
        indicator_of_notMem fun h => hj (key j h), smul_zero]
  refine hsum.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hw0 _]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd : 1 ≤ δ := ExtGrid.pos ⟨hw0, l, hl⟩
  rcases le_total M m with h | h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
    linarith
  rw [Finset.sum_Ico_eq_sub _ h]
  have hm : a/2 ≤ (m:ℝ) + 1 := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈a/2⌉₊ ≤ m + 1 by omega)
  by_cases hb : 0 ≤ b/2
  · linarith [(hl M).2, (hl m).1, Nat.floor_le hb]
  · have : M = 0 := Nat.floor_of_nonpos (not_le.mp hb).le
    rw [this] at h ⊢
    rw [Nat.le_zero.mp h, sub_self]
    linarith

private theorem sample_eq (w : ℤ → ℝ) {H : ℝ → ℝ} (hH : ∀ z, 0 ≤ H z) (hw : ∀ j, 0 ≤ w j)
    (hs : Summable fun j : ℕ => w ((j:ℤ)+1) * H (2*((j:ℝ)+1))) :
    ENNReal.ofReal (∑' j : ℕ, w ((j:ℤ)+1) * H (2*((j:ℝ)+1))) =
      ∫⁻ z, ENNReal.ofReal (H z) ∂gridMeasure w := by
  rw [gridMeasure, lintegral_sum_measure, ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (hw _) (hH _)) hs]
  refine tsum_congr fun j => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.ofReal_mul (hw _)]

private theorem sample_zero {H : ℝ → ℝ} {B : ℝ} (hB : ∀ z, B ≤ z → H z = 0) (w : ℤ → ℝ) {j : ℕ}
    (hj : j ∉ Finset.range ⌈B⌉₊) : w ((j:ℤ)+1) * H (2*((j:ℝ)+1)) = 0 := by
  have h1 : (⌈B⌉₊:ℝ) ≤ j := by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hj)
  have h2 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  rw [hB _ (by linarith [Nat.le_ceil B]), mul_zero]

/-- A weighted sampling of a row is at most its normalized integral plus the counting error. -/
theorem ext_sample_row (hF : QuadProfile F α) (ha : 0 < α) (hr : 0 < r) (hx : 0 < x) (hy : 0 < y)
    {w : ℤ → ℝ} (hw : ExtGrid w δ) :
    quadSample w (quadRow F α r x y) x y ≤ extIntegral F α r (x/y) + δ*α/y := by
  have hP := hF.pairing ha
  have hd : 0 ≤ δ := zero_le_one.trans hw.pos
  have hI : 0 ≤ extIntegral F α r (x/y) := by
    rw [extIntegral_eq]
    exact mul_nonneg ha.le (intervalIntegral.integral_nonneg zero_le_one fun b hb =>
      le_min zero_le_one (mul_nonneg (div_nonneg hx.le hy.le) (extT_nonneg hP hr.le hb)))
  have hs : Summable fun j : ℕ => w ((j:ℤ)+1) * quadRow F α r x y (2*((j:ℝ)+1)) :=
    summable_of_ne_finset_zero fun j hj =>
      sample_zero (fun z hz => pairingH_of_large hP hx hz) w hj
  have h := ext_row_measure hP hr hx hy hd (gridMeasure w) fun a b hab => grid_count hw hab
  have h1 := (sample_eq w (H := quadRow F α r x y) (fun z => pairingH_nonneg hx) hw.1 hs).trans_le h
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [quadSample, inv_mul_le_iff₀ (mul_pos hx hy)]
  exact h1

/-- (36), the first bound: in each of the three grids a row is at most (x m_F + δ_g α)/y. -/
theorem ext_row_le (hF : QuadProfile F α) (ha : 0 < α) (hr : 0 < r) (hx : 0 < x) (hy : 0 < y)
    {w : ℤ → ℝ} (hw : ExtGrid w δ) :
    quadSample w (quadRow F α r x y) x y ≤ (x * extMean F α r + δ*α)/y := by
  refine (ext_sample_row hF ha hr hx hy hw).trans ?_
  have h := extIntegral_le (hF.pairing ha) hr.le (div_nonneg hx.le hy.le)
    (t := 2) ⟨zero_le_two, le_rfl⟩
  rw [hF.top 2 le_rfl, extMoment_two hF ha] at h
  calc _ ≤ α - α + x/y * extMean F α r + δ*α/y := add_le_add h le_rfl
    _ = _ := by ring

/-! ### The reverse plus row -/

/-- A finite set of breaks inside [0,2] with the first two moments of the jumps. -/
private theorem breaks (hF : QuadProfile F α) : ∃ S : Finset ℝ, QuadPLOn F S ∧
    (∀ s ∈ S, 0 ≤ s ∧ s ≤ 2) ∧ ∑ s ∈ S, quadJump F s = 0 ∧ ∑ s ∈ S, quadJump F s * s = -α := by
  classical
  obtain ⟨S, hc, hS⟩ := hF.pl
  let T := S.filter fun s => 0 ≤ s ∧ s ≤ 2
  have hT : QuadPLOn F T := by
    refine ⟨hc, fun x hx => ?_⟩
    by_cases h : x ∈ S
    · have hx' : x < 0 ∨ 2 < x := by
        by_contra! h'
        exact hx (Finset.mem_filter.mpr ⟨h, h'⟩)
      rcases hx' with h' | h'
      · refine ⟨0, 0, ?_⟩
        filter_upwards [Iio_mem_nhds h'] with y hy
        rw [hF.zero y (le_of_lt hy)]; ring
      · refine ⟨0, α, ?_⟩
        filter_upwards [Ioi_mem_nhds h'] with y hy
        rw [hF.top y (le_of_lt hy)]; ring
    · exact hS x h
  have hz : ∀ᶠ x in Filter.atBot, F x = 0 := by
    filter_upwards [Filter.eventually_le_atBot 0] with x hx using hF.zero x hx
  have hin (s : ℝ) (hs : s ∈ T) := (Finset.mem_filter.mp hs).2
  have key (t : ℝ) (ht : 2 ≤ t) :
      t * ∑ s ∈ T, quadJump F s - ∑ s ∈ T, quadJump F s * s = α := by
    rw [← hF.top t ht, quad_hinge_expansion hT hz t, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [quadHinge, max_eq_right (by linarith [(hin s hs).2])]
    ring
  have h2 := key 2 le_rfl
  have h3 := key 3 (by norm_num)
  exact ⟨T, hT, hin, by linarith, by linarith⟩

private theorem jump_off {H : ℝ → ℝ} {S : Finset ℝ} (hH : QuadPLOn H S) {x : ℝ} (hx : x ∉ S) :
    quadJump H x = 0 := by
  obtain ⟨m, b, h⟩ := hH.2 x hx
  have hd : HasDerivAt H m x := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ h
    simpa using! ((hasDerivAt_id x).const_mul m).add_const b
  rw [quadJump, hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio x), sub_self]

private theorem var_eq {H : ℝ → ℝ} {S : Finset ℝ} (hH : QuadPLOn H S) :
    quadVar H = ∑ s ∈ S, |quadJump H s| := by
  refine finsum_eq_sum_of_support_subset _ fun s hs => ?_
  by_contra h
  exact hs (by simp only [jump_off hH h, abs_zero])

/-- The weighted count above a level, integrated over an interval of levels. -/
private theorem hinge_pair {w : ℤ → ℝ} {l : ℝ}
    (hl : ∀ m : ℕ, m + 1 + l ≤ ∑ j ∈ Finset.range m, w ((j:ℤ)+1) ∧
      ∑ j ∈ Finset.range m, w ((j:ℤ)+1) ≤ m + l + δ) {M : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2*M) :
    let D := ∑ j ∈ Finset.range M, w ((j:ℤ)+1) *
      (quadHinge a (2*((j:ℝ)+1)) - quadHinge b (2*((j:ℝ)+1)))
    let K := (b-a) * (∑ j ∈ Finset.range M, w ((j:ℤ)+1) - l) - (b^2-a^2)/4
    K - (b-a)*δ ≤ D ∧ D ≤ K := by
  intro D K
  -- The count of the grid points above the level c.
  let g (c : ℝ) : ℝ := ∑ j ∈ Finset.range M, w ((j:ℤ)+1) * if c < 2*((j:ℝ)+1) then 1 else 0
  have hg1 (u : ℝ) : IntervalIntegrable (fun c : ℝ => if c < u then (1:ℝ) else 0) volume a b := by
    refine Antitone.intervalIntegrable fun c d h => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h.trans_lt h1) h2
    · exact zero_le_one
    · exact le_rfl
  have hstep (u : ℝ) :
      ∫ c in a..b, (if c < u then (1:ℝ) else 0) = quadHinge a u - quadHinge b u := by
    have hd : ∀ c ∈ Ioo a b, HasDerivWithinAt (fun c => -max 0 (u-c)) (if c < u then (1:ℝ) else 0)
        (Ioi c) c := by
      intro c _
      split_ifs with h
      · have h1 : HasDerivWithinAt (fun c => c - u) 1 (Ioi c) c :=
          ((hasDerivAt_id c).sub_const u).hasDerivWithinAt
        refine h1.congr_of_eventuallyEq ?_ (by rw [max_eq_right (by linarith)]; ring)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with d hd
        rw [max_eq_right (sub_nonneg.mpr (le_of_lt hd))]; ring
      · have h1 : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) 0 (Ioi c) c := hasDerivWithinAt_const _ _ _
        have h := not_lt.mp h
        refine h1.congr (fun d hd => ?_) (by rw [max_eq_left (by linarith), neg_zero])
        have hd : c < d := hd
        rw [max_eq_left (by linarith), neg_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (by fun_prop : Continuous fun c => -max 0 (u-c)).continuousOn hd (hg1 u)]
    unfold quadHinge
    ring
  have hg2 : IntervalIntegrable g volume a b := by
    have h := IntervalIntegrable.sum (Finset.range M)
      fun (j : ℕ) _ => (hg1 (2*((j:ℝ)+1))).const_mul (w ((j:ℤ)+1))
    exact h.congr fun c _ => Finset.sum_apply _ _ _
  have hD : D = ∫ c in a..b, g c := by
    rw [intervalIntegral.integral_finsetSum fun j _ => (hg1 _).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [intervalIntegral.integral_const_mul, hstep]
  set T := ∑ j ∈ Finset.range M, w ((j:ℤ)+1) with hT
  have hgc (c : ℝ) (hc : c ∈ Icc a b) : T - l - c/2 - δ ≤ g c ∧ g c ≤ T - l - c/2 := by
    have h0 : 0 ≤ c/2 := by linarith [hc.1]
    have hm : ⌊c/2⌋₊ ≤ M := Nat.floor_le_of_le (by linarith [hc.2])
    have e : g c = T - ∑ j ∈ Finset.range ⌊c/2⌋₊, w ((j:ℤ)+1) := by
      rw [hT, ← Finset.sum_Ico_eq_sub _ hm]
      have hsub : Finset.Ico ⌊c/2⌋₊ M ⊆ Finset.Ico 0 M := Finset.Ico_subset_Ico_left (Nat.zero_le _)
      simp only [g]
      rw [Finset.range_eq_Ico, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have h1 : c/2 < (j+1 : ℕ) := (Nat.floor_lt h0).mp (by have := Finset.mem_Ico.mp hj; omega)
        push_cast at h1
        rw [ite_eq_left (by linarith), mul_one]
      · intro j hj hj'
        have h1 : ((j+1 : ℕ):ℝ) ≤ c/2 := (Nat.le_floor_iff h0).mp (by
          simp only [Finset.mem_Ico] at hj hj'; omega)
        push_cast at h1
        rw [ite_eq_right (by linarith), mul_zero]
    have h1 := hl ⌊c/2⌋₊
    have h2 := Nat.floor_le h0
    have h3 := Nat.lt_floor_add_one (c/2)
    rw [e]
    constructor <;> linarith [h1.1, h1.2]
  have hline (d : ℝ) : ∫ c in a..b, (d - c/2) = (b-a)*d - (b^2-a^2)/4 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun c : ℝ => c/2).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id, smul_eq_mul]
    ring
  have hi (d : ℝ) : IntervalIntegrable (fun c => d - c/2) volume a b :=
    (by fun_prop : Continuous fun c : ℝ => d - c/2).intervalIntegrable _ _
  have h1 := intervalIntegral.integral_mono_on hab (hi (T-l-δ)) hg2
    fun c hc => by linarith [(hgc c hc).1]
  have h2 := intervalIntegral.integral_mono_on hab hg2 (hi (T-l)) fun c hc => (hgc c hc).2
  rw [hline] at h1 h2
  rw [hD]
  constructor
  · simp only [K]; linarith
  · exact h2

/-- (36), the second bound: the reverse plus row is at most α + δ_g V_F/y in each grid. -/
theorem ext_plus_le (hF : QuadProfile F α) (hx : 0 < x) (hxy : x ≤ y) {w : ℤ → ℝ}
    (hw : ExtGrid w δ) :
    quadSample w (quadPlusRow F y x) y x ≤ α + δ*quadVar F/y := by
  have hy : 0 < y := hx.trans_le hxy
  obtain ⟨S, hS, hin, h0, h1⟩ := breaks hF
  obtain ⟨-, l, hl⟩ := hw
  have hz : ∀ᶠ x in Filter.atBot, F x = 0 := by
    filter_upwards [Filter.eventually_le_atBot 0] with x hx using hF.zero x hx
  let M := ⌈3*y+x⌉₊
  have hM : 3*y+x ≤ M := Nat.le_ceil _
  have hrow (z : ℝ) : quadPlusRow F y x z =
      ∑ s ∈ S, quadJump F s * (quadHinge (s*y+y-x) z - quadHinge (s*y+y+x) z) := by
    have h (c : ℝ) (s : ℝ) : y * quadHinge s ((z+c)/y) = quadHinge (s*y-c) z := by
      rw [quadHinge, quadHinge, mul_max_of_nonneg _ _ hy.le, mul_zero]
      congr 1
      field_simp
      ring
    have hmono : F ((z-x-y)/y) ≤ F ((z+x-y)/y) :=
      hF.mono (div_le_div_of_nonneg_right (by linarith) hy.le)
    rw [quadPlusRow, max_eq_right (sub_nonneg.mpr hmono), quad_hinge_expansion hS hz,
      quad_hinge_expansion hS hz ((z-x-y)/y), ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show s*y+y-x = s*y-(x-y) by ring, show s*y+y+x = s*y-(-x-y) by ring, ← h, ← h,
      show z+(x-y) = z+x-y by ring, show z+(-x-y) = z-x-y by ring]
    ring
  have htop (z : ℝ) (h : 3*y+x ≤ z) : quadPlusRow F y x z = 0 := by
    rw [quadPlusRow, hF.top _ ((le_div_iff₀ hy).mpr (by linarith)),
      hF.top _ ((le_div_iff₀ hy).mpr (by linarith)), sub_self, max_self, mul_zero]
  let D (s : ℝ) := ∑ j ∈ Finset.range M, w ((j:ℤ)+1) *
    (quadHinge (s*y+y-x) (2*((j:ℝ)+1)) - quadHinge (s*y+y+x) (2*((j:ℝ)+1)))
  have hsum : ∑' j : ℕ, w ((j:ℤ)+1) * quadPlusRow F y x (2*((j:ℝ)+1)) =
      ∑ s ∈ S, quadJump F s * D s := by
    rw [tsum_eq_sum fun j hj => sample_zero htop w hj]
    simp only [D, hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
  let C := ∑ j ∈ Finset.range M, w ((j:ℤ)+1) - l
  have hterm (s : ℝ) (hs : s ∈ S) : quadJump F s * D s ≤
      (2*x*C - x*y - x*δ) * quadJump F s - x*y * (quadJump F s * s) + x*δ * |quadJump F s| := by
    obtain ⟨hs0, hs2⟩ := hin s hs
    have hsy : 0 ≤ s*y := mul_nonneg hs0 hy.le
    have hsy2 : s*y ≤ 2*y := mul_le_mul_of_nonneg_right hs2 hy.le
    obtain ⟨h3, h4⟩ := hinge_pair (δ := δ) hl (M := M) (a := s*y+y-x) (b := s*y+y+x)
      (by linarith) (by linarith) (by linarith)
    have e : D s = 2*x*C - x*(s*y+y) - x*δ + (D s - (2*x*C - x*(s*y+y) - x*δ)) := by ring
    have h5 : |D s - (2*x*C - x*(s*y+y) - x*δ)| ≤ x*δ := by
      rw [abs_le]
      constructor
      · simp only [D, C]; linarith
      · simp only [D, C]; linarith
    have h6 : quadJump F s * (D s - (2*x*C - x*(s*y+y) - x*δ)) ≤ |quadJump F s| * (x*δ) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _))
    rw [e]
    linarith
  have htot := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h0, h1, ← var_eq hS, ← hsum] at htot
  rw [quadSample, inv_mul_le_iff₀ (mul_pos hy hx)]
  refine htot.trans (le_of_eq ?_)
  field_simp
  ring

/-- Dropping the linear term only increases a row. -/
theorem ext_row_le_plus (hx : 0 < x) (z : ℝ) : quadRow F α r x y z ≤ quadPlusRow F x y z :=
  mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left (le_max_left _ _) _)) hx.le

/-- The middle comparison of (36): the reverse row is at most the reverse plus row. -/
theorem ext_reverse_le_plus (hF : QuadProfile F α) (ha : 0 < α) (hx : 0 < x) (hy : 0 < y)
    {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j) :
    quadSample w (quadRow F α r y x) y x ≤ quadSample w (quadPlusRow F y x) y x := by
  have hP := hF.pairing ha
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_pos hy hx).le)
  refine Summable.tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (ext_row_le_plus hy _) (hw _)) ?_ ?_
  · exact summable_of_ne_finset_zero fun j hj =>
      sample_zero (fun z hz => pairingH_of_large hP hy hz) w hj
  · exact summable_of_ne_finset_zero fun j hj =>
      sample_zero (fun z hz => pairingHPlus_of_large hP hy hz) w hj

/-- (36), the second bound for the reverse ordinary or rightward row. -/
theorem ext_reverse_le (hF : QuadProfile F α) (ha : 0 < α) (hx : 0 < x) (hxy : x ≤ y)
    {w : ℤ → ℝ} (hw : ExtGrid w δ) :
    quadSample w (quadRow F α r y x) y x ≤ α + δ*quadVar F/y :=
  (ext_reverse_le_plus hF ha hx (hx.trans_le hxy) hw.1).trans (ext_plus_le hF hx hxy hw)

/-! ### Display (37) with the evaluated integral -/

/-- (37), upper bound, for a row in either orientation. -/
theorem ext_error_row (hF : QuadProfile F α) (ha : 0 < α) (hr : 0 < r) (hr2 : r ≤ 2) (hx : 0 < x)
    (hy : 0 < y) {w : ℤ → ℝ} {τ : ℝ} (hw : QuadGrid w τ) :
    quadSample w (quadRow F α r x y) x y ≤
      extIntegral F α r (x/y) + τ*(quadVar F + α/r)/(4*x*y) := by
  have h := le_of_abs_le (quad_error_row hF hr hr2 hx hy hw)
  rw [← ext_integral_row hF ha hr hx hy]
  exact sub_le_iff_le_add'.mp h

/-- (37), upper bound, for the reverse plus row. -/
theorem ext_error_plus (hF : QuadProfile F α) (ha : 0 < α) (hx : 0 < x) (hxy : x ≤ y)
    {w : ℤ → ℝ} {τ : ℝ} (hw : QuadGrid w τ) :
    quadSample w (quadPlusRow F y x) y x ≤ α + τ*quadVar F/(4*y*x) := by
  have h := le_of_abs_le (quad_error_plus hF hx hxy hw)
  have h1 := ext_integral_plus hF ha (hx.trans_le hxy) hx
  have h2 : pairingHPlus F y x = quadPlusRow F y x := rfl
  rw [h2] at h1
  rw [h1] at h
  exact sub_le_iff_le_add'.mp h

/-! ### The full grid -/

theorem pairingR_eq_sample (F : ℝ → ℝ) (α r x y : ℝ) :
    pairingR F α r x y = quadSample (fun _ => 1) (quadRow F α r x y) x y := by
  simp only [pairingR, quadSample, one_mul, div_eq_inv_mul]
  rfl

theorem pairingRPlus_eq_sample (F : ℝ → ℝ) (x y : ℝ) :
    pairingRPlus F x y = quadSample (fun _ => 1) (quadPlusRow F x y) x y := by
  simp only [pairingRPlus, quadSample, one_mul, div_eq_inv_mul]
  rfl

/-- (36) for the row of (3): R(x,y) ≤ (x m_F + α)/y. -/
theorem pairingR_le (hF : QuadProfile F α) (ha : 0 < α) (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    pairingR F α r x y ≤ (x * extMean F α r + α)/y := by
  simpa only [one_mul, ← pairingR_eq_sample] using ext_row_le hF ha hr hx hy extGrid_full

/-- (36) for the reverse plus row: R⁺(y,x) ≤ α + V_F/y. -/
theorem pairingRPlus_le (hF : QuadProfile F α) (hx : 0 < x) (hxy : x ≤ y) :
    pairingRPlus F y x ≤ α + quadVar F/y := by
  simpa only [one_mul, ← pairingRPlus_eq_sample] using ext_plus_le hF hx hxy extGrid_full

/-- (36) for the reverse row: R(y,x) ≤ R⁺(y,x). -/
theorem pairingR_le_plus (hF : QuadProfile F α) (ha : 0 < α) (hx : 0 < x) (hy : 0 < y) :
    pairingR F α r x y ≤ pairingRPlus F x y := by
  simpa only [← pairingR_eq_sample, ← pairingRPlus_eq_sample] using
    ext_reverse_le_plus (r := r) hF ha hy hx extGrid_full.1

/-- (36) for the reverse row: R(y,x) ≤ α + V_F/y. -/
theorem pairingR_reverse_le (hF : QuadProfile F α) (ha : 0 < α) (hx : 0 < x) (hxy : x ≤ y) :
    pairingR F α r y x ≤ α + quadVar F/y :=
  (pairingR_le_plus hF ha (hx.trans_le hxy) hx).trans (pairingRPlus_le hF hx hxy)

end LonelyRunner.Gain55
