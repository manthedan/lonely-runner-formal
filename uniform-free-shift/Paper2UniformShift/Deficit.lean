module

public import Paper2UniformShift.Prob
import Mathlib.Tactic

/-! # The window inequality with a gain at loose runners

A runner that has a close predecessor but is not the end of a join makes the forest inequality strict
for a definite set of windows. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

variable {k : ℕ} {v : Fin k → ℤ} {α : Fin k → ℝ}

variable (v α) in
/-- The predecessor of `j` is at distance less than `c - e`, its successor is at distance at least
`e`, and no join for the length `b` ends at `j`. -/
def Loose (c e b : ℝ) (j : Fin k) (t : ℝ) : Prop :=
  (∃ i, i ≠ j ∧ Succ v α i j t ∧ gp v α i j t < c - e) ∧
    (∀ l, l ≠ j → Succ v α j l t → e ≤ gp v α j l t) ∧
    ∀ i, i ≠ j → gp v α i j t < c → ¬Succ v α i j (jt v α b i j t)

theorem lt_div_iff_gp {c : ℝ} {i j : Fin k} {t : ℝ} :
    disp v α i j t < c / k ↔ gp v α i j t < c := by
  rw [lt_div_iff₀ (card_pos_of i), mul_comm]; rfl

theorem disp_eq_back_sub {z : ℝ} {i j : Fin k} {t : ℝ} (h : back v α z i t ≤ back v α z j t) :
    disp v α j i t = back v α z j t - back v α z i t := by
  have h1 := Int.floor_add_fract (z - pos v α i t)
  have h2 := Int.floor_add_fract (z - pos v α j t)
  refine fract_eq_of (⌊z - pos v α j t⌋ - ⌊z - pos v α i t⌋) ?_ (by linarith)
    (by linarith [back_lt_one (v := v) (α := α) z j t, back_nonneg (v := v) (α := α) z i t])
  simp only [back]; push_cast; linarith

theorem Loose.le_disp {c e b t ℓ : ℝ} (hreg : Regular v α ℓ t) {i j : Fin k} (hij : i ≠ j)
    (h : Loose v α c e b j t) : e ≤ gp v α j i t := by
  obtain ⟨l, hl, hs, hmin⟩ := exists_succ hreg hij
  exact (h.2.1 l hl hs).trans (mul_le_mul_of_nonneg_left (hmin i hij) (Nat.cast_nonneg _))

/-- At most one loose runner is at the front of a window. -/
theorem Loose.unique {c e b t ℓ z : ℝ} (hreg : Regular v α ℓ t) {i j : Fin k}
    (hi : Loose v α c e b i t) (hj : Loose v α c e b j t) (hzi : back v α z i t < e / k)
    (hzj : back v α z j t < e / k) : i = j := by
  have key : ∀ {i j : Fin k}, i ≠ j → Loose v α c e b j t → back v α z j t < e / k →
      back v α z i t ≤ back v α z j t → False := by
    intro i j hij hj hzj h
    have h1 := hj.le_disp hreg hij
    have h2 : disp v α j i t < e / k := by
      rw [disp_eq_back_sub h]; linarith [back_nonneg (v := v) (α := α) z i t]
    exact absurd (lt_div_iff_gp.1 h2) (not_lt.2 h1)
  by_contra hij
  rcases le_total (back v α z i t) (back v α z j t) with h | h
  · exact key hij hj hzj h
  · exact key (Ne.symm hij) hi hzi h

/-- **The window inequality with a gain.** -/
theorem joins_add_loose_le (hv : Function.Injective v) {b c e t : ℝ} (hcb : c < b)
    (hbk : b < k) (hreg : Regular v α (c / k) t) (z : ℝ) :
    ((joins v α (c / k) (b / k) z t).card : ℝ≥0∞) +
        ∑ j, chi (Loose v α c e b j t) * chi (back v α z j t < e / k)
      ≤ (((win v α (c / k) z t).card - 1 : ℕ) : ℝ≥0∞) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [joins]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hcb' : c / k < b / k := by gcongr
  have hbk' : b / k < 1 := (div_lt_one hk').2 hbk
  by_cases hex : ∃ j, Loose v α c e b j t ∧ back v α z j t < e / k
  swap
  · rw [Finset.sum_eq_zero, add_zero]
    · exact Nat.cast_le.2 (joins_card_le hv hcb' hbk' hreg z)
    · intro j _
      by_cases h : Loose v α c e b j t
      · rw [chi_false fun h' => hex ⟨j, h, h'⟩, mul_zero]
      · rw [chi_false h, zero_mul]
  obtain ⟨j, hj, hz⟩ := hex
  rw [Finset.sum_eq_single j, chi_true hj, chi_true hz, one_mul]
  rotate_left
  · intro i _ hij
    by_cases h : Loose v α c e b i t
    · rw [chi_false fun h' => hij (h.unique hreg hj h' hz), mul_zero]
    · rw [chi_false h, zero_mul]
  · exact fun h => absurd (Finset.mem_univ j) h
  obtain ⟨i, hij, -, hlt⟩ := hj.1
  have hi : back v α z i t < c / k := by
    have h1 : disp v α i j t < (c - e) / k := lt_div_iff_gp.2 hlt
    have h2 : back v α z j t + disp v α i j t < c / k := by
      have : c / k = e / k + (c - e) / k := by ring
      linarith
    rw [back_eq_add (by linarith)]; exact h2
  have h1 := joins_card_succ_le hv hcb' hbk' hreg z (S := (win v α (c / k) z t).erase j)
    ⟨i, Finset.mem_erase.2 ⟨hij, mem_win.2 hi⟩⟩ (Finset.erase_subset _ _) (by
      intro f hf
      obtain ⟨m1, m2⟩ := mem_win_of_mem_joins hcb' hbk' hf
      obtain ⟨h1, h2, h3, h4⟩ := mem_joins.1 hf
      refine ⟨Finset.mem_erase.2 ⟨?_, m1⟩, Finset.mem_erase.2 ⟨?_, m2⟩⟩
      · intro h
        have h5 := back_of_mem_joins hcb' hbk' hf
        have h6 : disp v α f.1 f.2 t < e / k := by
          rw [h] at h5 ⊢; linarith [back_nonneg (v := v) (α := α) z f.2 t]
        have h7 := lt_div_iff_gp.1 h6
        rw [h] at h7 h2
        exact absurd h7 (not_lt.2 (hj.le_disp hreg h2.symm))
      · intro h
        rw [joinTime_eq] at h4
        rw [h] at h2 h3 h4
        exact hj.2.2 _ h2 (lt_div_iff_gp.1 h3) h4)
  have h2 := Finset.card_erase_lt_of_mem (s := win v α (c / k) z t) (a := j) (by
    by_contra h
    rw [Finset.erase_eq_of_notMem h] at h1
    have h3 := joins_card_succ_le hv hcb' hbk' hreg z
      ⟨i, mem_win.2 hi⟩ subset_rfl fun f hf => mem_win_of_mem_joins hcb' hbk' hf
    refine h (mem_win.2 ?_)
    have := (div_pos_iff_of_pos_right hk').1 ((back_nonneg (v := v) (α := α) z j t).trans_lt hz)
    have h4 := gp_nonneg (v := v) (α := α) i j t
    exact hz.trans_le (by gcongr; linarith))
  exact_mod_cast (by omega : (joins v α (c / k) (b / k) z t).card + 1
    ≤ (win v α (c / k) z t).card - 1)

/-! ### Integration over the windows and the times -/

theorem measurable_loose (c e b : ℝ) (j : Fin k) : Measurable fun t => Loose v α c e b j t := by
  unfold Loose
  exact (Measurable.exists fun i => measurable_const.and ((measurable_succ i j).and
      (measurable_lt (measurable_gp i j) measurable_const))).and
    ((Measurable.forall fun i => measurable_const.imp ((measurable_succ j i).imp
      (measurable_le measurable_const (measurable_gp j i)))).and
    (Measurable.forall fun i => measurable_const.imp ((measurable_lt (measurable_gp i j)
      measurable_const).imp (measurable_succ_jt b i j).not)))

/-- The integral of the tent function. -/
theorem lintegral_tent {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    ∫⁻ x in Ico (0 : ℝ) d, ENNReal.ofReal (c - x) = ENNReal.ofReal (c ^ 2 / 2) := by
  have h1 : ∫⁻ x in Ico (0 : ℝ) d, ENNReal.ofReal (c - x)
      = ∫⁻ x in Ico (0 : ℝ) c, ENNReal.ofReal (c - x) := by
    rw [← Ico_union_Ico_eq_Ico hc hcd, lintegral_union measurableSet_Ico Ico_disjoint_Ico_same,
      setLIntegral_congr_fun (s := Ico c d) (g := fun _ => 0) measurableSet_Ico
        fun x hx => ofReal_of_nonpos (by linarith [hx.1])]
    simp
  rw [h1, setLIntegral_congr Ico_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal,
    ← intervalIntegral.integral_of_le hc]
  · congr 1
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun x hx => by
      simp only [Pi.zero_apply]; linarith [hx.2])

/-- The window inequality with a gain, at one time. -/
theorem window_ineq_at (hv : Function.Injective v) (hk : 0 < k) {b c e t : ℝ}
    (hc : 0 < c) (hcb : c < b) (hbk : b < k) (hec : e ≤ c) (hk2 : 2 ≤ k)
    (hreg : Regular v α (c / k) t) :
    (∑ e : Fin k × Fin k, chi (e.1 ≠ e.2) * (chi (Succ v α e.1 e.2 (jt v α b e.1 e.2 t)) *
        ENNReal.ofReal ((c - gp v α e.1 e.2 t) / k))) +
        (∑ j, chi (Loose v α c e b j t)) * ENNReal.ofReal (e / k) + 1
      ≤ ENNReal.ofReal c + ∑ e : Fin k × Fin k, chi (e.1 ≠ e.2) * (chi (Succ v α e.1 e.2 t) *
        ENNReal.ofReal ((gp v α e.1 e.2 t - c) / k)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc1 : c / k ≤ 1 := (div_le_one hk').2 (by linarith)
  have he1 : e / k ≤ 1 := (div_le_one hk').2 (by linarith)
  have hm : ∀ i : Fin k, Measurable fun z => chi (back v α z i t < e / k) := fun i =>
    measurable_chi (measurableSet_lt ((measurable_back i).comp measurable_prodMk_left)
      measurable_const)
  have h1 := lintegral_mono (μ := volume.restrict I01)
    fun z => joins_add_loose_le (e := e) hv hcb hbk hreg z
  rw [lintegral_add_right _ (Finset.measurable_fun_sum _ fun j _ => (hm j).const_mul _),
    lintegral_joins hc1, lintegral_finsetSum _ fun j _ => (hm j).const_mul _] at h1
  have h2 := lintegral_win_add (v := v) (α := α) hc1 t
  have h3 := lintegral_empty_le (v := v) (α := α) (by simpa using hk2) (by positivity) hreg
  have h4 : ∀ j, ∫⁻ z in I01, chi (Loose v α c e b j t) * chi (back v α z j t < e / k)
      = chi (Loose v α c e b j t) * ENNReal.ofReal (e / k) := fun j => by
    rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top one_ne_top (chi_le_one _)),
      lintegral_back he1]
  simp only [h4, ← Finset.sum_mul] at h1
  have h5 : ∀ x y : ℝ, k * x = y → x = y / k := fun x y h => by rw [← h]; field_simp
  calc _ = (∑ e : Fin k × Fin k, chi (Join v α (c / k) (b / k) e.1 e.2 t) *
          ENNReal.ofReal (c / k - disp v α e.1 e.2 t)) +
        (∑ j, chi (Loose v α c e b j t)) * ENNReal.ofReal (e / k) + 1 := by
        congr 2
        refine Finset.sum_congr rfl fun e _ => ?_
        have e1 : (c - gp v α e.1 e.2 t) / k = c / k - disp v α e.1 e.2 t := by
          unfold gp; field_simp
        rw [e1, ← mul_assoc]
        by_cases h : disp v α e.1 e.2 t < c / k
        · rw [← chi_and, Join, joinTime_eq]; simp [h]
        · rw [ofReal_of_nonpos (by linarith), mul_zero, mul_zero]
    _ ≤ (∫⁻ z in I01, (((win v α (c / k) z t).card - 1 : ℕ) : ℝ≥0∞)) + 1 := by gcongr
    _ ≤ _ := by
        rw [h2, Fintype.card_fin, mul_div_cancel₀ _ hk'.ne']
        gcongr
        refine h3.trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
        rw [chi_and, mul_assoc]
        congr 3
        unfold gp; field_simp

/-- **The window inequality.** Here `dens b` is twice the mean number of joins per runner in a window of
length `1`. -/
theorem window_ineq (hv : Function.Injective v) (hk2 : 2 ≤ k) {b c e : ℝ}
    (hc : 0 < c) (hcb : c < b) (hbk : b < k) (hec : e ≤ c) :
    dens v α b * ENNReal.ofReal (c ^ 2 / 2) + ENNReal.ofReal e * prob (Loose v α c e b) + 1
      ≤ ENNReal.ofReal c + ∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal (x - c) := by
  have hk : 0 < k := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hreg : ∀ᵐ t ∂volume.restrict I01, Regular v α (c / k) t :=
    ae_restrict_of_ae (ae_regular hv _)
  have h1 := lintegral_mono_ae (hreg.mono fun t ht =>
    window_ineq_at hv hk hc hcb hbk hec hk2 ht)
  have m1 : ∀ i j, Measurable fun t => chi (Succ v α i j (jt v α b i j t)) *
      ENNReal.ofReal ((c - gp v α i j t) / k) := fun i j =>
    (measurable_chi_jt b i j).mul (by fun_prop)
  have m2 : ∀ i j, Measurable fun t => chi (Succ v α i j t) *
      ENNReal.ofReal ((gp v α i j t - c) / k) := fun i j =>
    (measurable_chi_succ i j).mul (by fun_prop)
  have m3 : ∀ j, Measurable fun t => chi (Loose v α c e b j t) := fun j =>
    measurable_chi' (measurable_loose c e b j)
  have m4 : Measurable fun t => ∑ j, chi (Loose v α c e b j t) :=
    Finset.measurable_fun_sum _ fun j _ => m3 j
  have m5 : Measurable fun t => ∑ e : Fin k × Fin k, chi (e.1 ≠ e.2) *
      (chi (Succ v α e.1 e.2 (jt v α b e.1 e.2 t)) *
        ENNReal.ofReal ((c - gp v α e.1 e.2 t) / k)) :=
    Finset.measurable_fun_sum _ fun e _ => (m1 e.1 e.2).const_mul _
  rw [lintegral_add_right _ measurable_const, lintegral_add_left m5, lintegral_pairs m1,
    lintegral_mul_const _ m4, lintegral_finsetSum _ fun j _ => m3 j,
    lintegral_add_left measurable_const, lintegral_pairs m2,
    pairSum_join hv b fun x => ENNReal.ofReal ((c - x) / k),
    pairSum_succ hv (φ := fun x => ENNReal.ofReal ((x - c) / k)) (by fun_prop)] at h1
  have e1 : ∀ x : ℝ, ENNReal.ofReal (x / k) = ENNReal.ofReal (1 / k) * ENNReal.ofReal x := fun x => by
    rw [← ofReal_mul (by positivity)]; congr 1; ring
  have e2 : ENNReal.ofReal k * ENNReal.ofReal (1 / k) = 1 := by
    rw [← ofReal_mul hk'.le, mul_one_div_cancel hk'.ne', ofReal_one]
  simp only [e1 (c - _), e1 (_ - c), lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ico, sub_zero, ofReal_one, mul_one, mul_left_comm (dens v α _)] at h1
  rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_const_mul' _ _ ofReal_ne_top,
    lintegral_tent hc.le (by linarith), mul_left_comm (dens v α b),
    ← mul_assoc (ENNReal.ofReal k) (ENNReal.ofReal (1 / k)),
    ← mul_assoc (ENNReal.ofReal k) (ENNReal.ofReal (1 / k)), e2, one_mul, one_mul, e1 e] at h1
  convert h1 using 3
  simp only [prob, ← lintegral_chi (measurable_loose c e b _)]
  ring

end Paper2
