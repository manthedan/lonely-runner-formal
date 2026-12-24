module

public import Paper2UniformShift.Maximal
import Mathlib.Tactic

/-! # Consecutive runners stay consecutive

If all gaps are at most `2 + ρ` with `ρ` small, then the turnover is small on average over the length
`b ∈ (1, 2)`. Hence for most labels and times the runner and its successor remain consecutive for nearly
all displacements in `(0, 2)`, in every interval around the present displacement. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

variable {k : ℕ} {v : Fin k → ℤ} {α : Fin k → ℝ}

/-- A mean of a periodic function is a sum of integrals over the branches. -/
theorem mean_branch (hv : Function.Injective v) {f : Fin k → Fin k → ℝ → ℝ≥0∞}
    (hf : ∀ i j, Function.Periodic (f i j) 1) :
    mean f = ENNReal.ofReal (1 / k) * ∑ e : Fin k × Fin k, chi (e.1 ≠ e.2) *
      (ENNReal.ofReal (1 / (k * nb v e.1 e.2)) *
        ∑ n ∈ Finset.range (nb v e.1 e.2), ∫⁻ x in Ico (0 : ℝ) k, f e.1 e.2 (br v α e.1 e.2 n x)) := by
  unfold mean pairSum
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e.1 = e.2
  · rw [chi_false (not_not.2 he), zero_mul, zero_mul]
  · rw [lintegral_branch (α := α) hv he (hf _ _)]

/-! ### The turnover on average -/

theorem turnover_le_one (hv : Function.Injective v) (hk : 2 ≤ k) (b : ℝ) : turnover v α b ≤ 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have m1 : Measurable fun x : ℝ => chi (x < 1) :=
    measurable_chi' (measurable_lt measurable_id measurable_const)
  calc turnover v α b ≤ mean fun i j t => chi (gp v α i j t < 1) :=
        mean_mono fun i j _ => .of_forall fun t => by
          calc _ ≤ chi (gp v α i j t < 1) * 1 := mul_le_mul_right (chi_le_one _) _
            _ = _ := mul_one _
    _ ≤ ENNReal.ofReal (1 / k) * ∑ _e : Fin k × Fin k, ENNReal.ofReal (1 / k) := by
        unfold mean pairSum
        gcongr with e
        by_cases he : e.1 = e.2
        · rw [chi_false (not_not.2 he), zero_mul]; exact zero_le
        rw [chi_true he, one_mul, lintegral_gp hv he fun x => chi (x < 1),
          lintegral_chi_lt_one (by omega), mul_one]
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          ← ofReal_natCast, ← ofReal_mul (by positivity), ← ofReal_mul (by positivity),
          ← ofReal_one]
        congr 1; push_cast; field_simp

theorem dens_eq_zero (hv : Function.Injective v) {w : ℝ}
    (hW : ∀ i j t, i ≠ j → Succ v α i j t → gp v α i j t ≤ w) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) k)
    (hxw : w < x) : dens v α x = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases he : e.1 = e.2
  · rw [chi_false (not_not.2 he), zero_mul]
  rw [Finset.sum_eq_zero fun n _ => chi_false fun h => ?_, mul_zero, mul_zero]
  have := hW _ _ _ he h
  rw [gp_br hv he n hx] at this
  linarith

/-- **The turnover is small on average.** -/
theorem lintegral_turnover_le (hv : Function.Injective v) (hk : 3 ≤ k) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1)
    (hW : ∀ i j t, i ≠ j → Succ v α i j t → gp v α i j t ≤ 2 + κ ^ 6) :
    ∫⁻ b in Ioo (1 : ℝ) 2, turnover v α b ≤ ENNReal.ofReal (23 * κ) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have md := measurable_dens (v := v) (α := α)
  obtain ⟨h, hh⟩ : ∃ h, h = κ ^ 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = κ ^ 6 := ⟨_, rfl⟩
  rw [← hρ] at hW
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh1 : h ≤ κ := by rw [hh]; nlinarith
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ]; exact pow_le_one₀ hκ.le hκ1
  set T := ∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal (x - 1) with hT
  have hTt : T ≠ ∞ := lintegral_dens_sub_ne_top hv (by omega) zero_le_one
  set T1 := ∫⁻ x in Ioo (1 : ℝ) 2, dens v α x * ENNReal.ofReal (x - 1) with hT1
  -- the first moment comes from the lengths in `(1, 2)`
  have h1 : T ≤ T1 + ENNReal.ofReal (2 * ρ) := by
    have h2 : T ≤ ∫⁻ x, ((Ioo (1 : ℝ) 2).indicator (fun x => dens v α x * ENNReal.ofReal (x - 1)) x +
        (Icc (2 : ℝ) (2 + ρ)).indicator (fun _ => ENNReal.ofReal 2) x) := by
      rw [hT, ← lintegral_indicator measurableSet_Ico]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Ico (0 : ℝ) k
      swap
      · rw [indicator_of_notMem hx]; exact zero_le
      rw [indicator_of_mem hx]
      rcases le_or_gt x 1 with h3 | h3
      · rw [ofReal_of_nonpos (by linarith), mul_zero]; exact zero_le
      rcases lt_or_ge x 2 with h4 | h4
      · rw [indicator_of_mem (⟨h3, h4⟩ : x ∈ Ioo 1 2)]; exact le_self_add
      rcases lt_or_ge (2 + ρ) x with h5 | h5
      · rw [dens_eq_zero hv hW hx h5, zero_mul]; exact zero_le
      refine le_add_left ?_
      rw [indicator_of_mem (⟨h4, h5⟩ : x ∈ Icc 2 (2 + ρ))]
      calc _ ≤ 1 * ENNReal.ofReal 2 := by
            gcongr
            · exact dens_le_one hv x
            · linarith
        _ = _ := one_mul _
    refine h2.trans ?_
    have hm : Measurable fun x : ℝ => dens v α x * ENNReal.ofReal (x - 1) := by fun_prop
    rw [lintegral_add_left (hm.indicator measurableSet_Ioo),
      lintegral_indicator measurableSet_Ioo, lintegral_indicator_const measurableSet_Icc,
      Real.volume_Icc, ← ofReal_mul (by norm_num), add_sub_cancel_left]
  -- the deficit
  set D : ℝ → ℝ≥0∞ := fun b => T - dens v α b * ENNReal.ofReal (1 / 2) with hD
  have hle : ∀ b ∈ Ioo (1 : ℝ) 2, dens v α b * ENNReal.ofReal (1 / 2) ≤ T := by
    intro b hb
    have h3 := window_ineq (α := α) hv (by omega) (b := b) (c := 1) (e := 0) one_pos hb.1
      (by linarith [hb.2]) zero_le_one
    rw [ofReal_zero, zero_mul, add_zero, one_pow, add_comm, ofReal_one] at h3
    exact (ENNReal.add_le_add_iff_left one_ne_top).1 h3
  have mD : Measurable D := by fun_prop
  have h4 : ∫⁻ b in Ioo (1 : ℝ) 2, ENNReal.ofReal (b - 1) * D b ≤ ENNReal.ofReal ρ := by
    have hw : ∫⁻ b in Ioo (1 : ℝ) 2, ENNReal.ofReal (b - 1) = ENNReal.ofReal (1 / 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
        simp; norm_num
      · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with b hb
        simp only [Pi.zero_apply]; linarith [hb.1]
    have h5 : (∫⁻ b in Ioo (1 : ℝ) 2, ENNReal.ofReal (b - 1) * D b) + ENNReal.ofReal (1 / 2) * T1
        = ENNReal.ofReal (1 / 2) * T := by
      have e : ENNReal.ofReal (1 / 2) * T = ∫⁻ b in Ioo (1 : ℝ) 2, ENNReal.ofReal (b - 1) * T := by
        rw [lintegral_mul_const _ (by fun_prop), hw]
      rw [e, hT1, ← lintegral_const_mul' _ _ ofReal_ne_top, ← lintegral_add_left (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun b hb => ?_
      calc _ = ENNReal.ofReal (b - 1) * (D b + dens v α b * ENNReal.ofReal (1 / 2)) := by ring
        _ = _ := by rw [hD]; simp only; rw [tsub_add_cancel_of_le (hle b hb)]
    have hT1t : T1 ≠ ∞ := by
      refine ne_top_of_le_ne_top hTt (lintegral_mono_set fun x hx => ⟨?_, ?_⟩)
      · linarith [hx.1]
      · linarith [hx.2]
    have h6 : (∫⁻ b in Ioo (1 : ℝ) 2, ENNReal.ofReal (b - 1) * D b) + ENNReal.ofReal (1 / 2) * T1
        ≤ ENNReal.ofReal ρ + ENNReal.ofReal (1 / 2) * T1 := by
      rw [h5]
      calc _ ≤ ENNReal.ofReal (1 / 2) * (T1 + ENNReal.ofReal (2 * ρ)) := by gcongr
        _ = _ := by
          rw [mul_add, ← ofReal_mul (by norm_num), add_comm]
          congr 2; ring
    exact (ENNReal.add_le_add_iff_right (mul_ne_top ofReal_ne_top hT1t)).1 h6
  have h7 : ∀ b ∈ Ioo (1 : ℝ) 2, turnover v α b ≤ (Ioc (1 : ℝ) (1 + h)).indicator 1 b +
      (ENNReal.ofReal (9 / κ ^ 3 / h) * (ENNReal.ofReal (b - 1) * D b) +
        ENNReal.ofReal (13 * κ)) := by
    intro b hb
    rcases le_or_gt b (1 + h) with h8 | h8
    · rw [indicator_of_mem (⟨hb.1, h8⟩ : b ∈ Ioc 1 (1 + h))]
      exact (turnover_le_one hv (by omega) b).trans le_self_add
    refine le_add_left ?_
    have h9 := turnover_le (α := α) hv (by omega) hκ hκ1 (by rwa [← hh]) (by linarith [hb.2] : b < k)
    rw [← hT] at h9
    have h10 : ENNReal.ofReal (9 / κ ^ 3) * (dens v α b * ENNReal.ofReal (1 / 2)) ≠ ∞ :=
      mul_ne_top ofReal_ne_top (ne_top_of_le_ne_top hTt (hle b hb))
    have h11 : turnover v α b ≤ ENNReal.ofReal (9 / κ ^ 3) * D b + ENNReal.ofReal (13 * κ) := by
      refine (ENNReal.add_le_add_iff_right h10).1 (h9.trans (le_of_eq ?_))
      calc _ = ENNReal.ofReal (9 / κ ^ 3) * (D b + dens v α b * ENNReal.ofReal (1 / 2)) +
            ENNReal.ofReal (13 * κ) := by rw [hD]; simp only; rw [tsub_add_cancel_of_le (hle b hb)]
        _ = _ := by ring
    refine h11.trans (add_le_add_left ?_ _)
    rw [← mul_assoc, ← ofReal_mul (by positivity)]
    refine mul_le_mul_left (ofReal_le_ofReal ?_) _
    calc 9 / κ ^ 3 = 9 / κ ^ 3 / h * h := by field_simp
      _ ≤ _ := by gcongr; linarith
  calc _ ≤ ∫⁻ b in Ioo (1 : ℝ) 2, ((Ioc (1 : ℝ) (1 + h)).indicator 1 b +
      (ENNReal.ofReal (9 / κ ^ 3 / h) * (ENNReal.ofReal (b - 1) * D b) +
        ENNReal.ofReal (13 * κ))) := setLIntegral_mono' measurableSet_Ioo h7
    _ = (∫⁻ b in Ioo (1 : ℝ) 2, (Ioc (1 : ℝ) (1 + h)).indicator 1 b) +
      (ENNReal.ofReal (9 / κ ^ 3 / h) * (∫⁻ b in Ioo (1 : ℝ) 2, ENNReal.ofReal (b - 1) * D b) +
        ENNReal.ofReal (13 * κ)) := by
        rw [lintegral_add_left (measurable_one.indicator measurableSet_Ioc),
          lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ofReal_ne_top,
          setLIntegral_const, Real.volume_Ioo]
        norm_num
    _ ≤ ENNReal.ofReal h + (ENNReal.ofReal (9 / κ ^ 3 / h) * ENNReal.ofReal ρ +
        ENNReal.ofReal (13 * κ)) := by
        gcongr
        refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
        rw [lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc, add_sub_cancel_left]
    _ ≤ _ := by
        rw [← ofReal_mul (by positivity), ← ofReal_add (by positivity) (by positivity),
          ← ofReal_add (by positivity) (by positivity)]
        refine ofReal_le_ofReal ?_
        have : 9 / κ ^ 3 / h * ρ = 9 * κ := by rw [hh, hρ]; field_simp
        rw [this]; linarith

/-! ### Persistence -/

variable (v α) in
/-- Around the present displacement of the pair there is an interval in which the pair fails to be
consecutive on a proportion more than `ε`. -/
def Bad (ε : ℝ) (i j : Fin k) (t : ℝ) : Prop :=
  gp v α i j t ∈ heavy {y | y ∈ Ioo 0 2 ∧ ¬Succ v α i j (jt v α y i j t)} ε

theorem measurable_heavy {P : ℝ → ℝ → Prop} (hP : MeasurableSet {q : ℝ × ℝ | P q.1 q.2}) {g : ℝ → ℝ}
    (hg : Measurable g) (ε : ℝ) : Measurable fun t => g t ∈ heavy {y | P t y} ε := by
  unfold heavy
  refine Measurable.exists fun a => Measurable.exists fun b => ?_
  refine (measurable_lt measurable_const hg).and ((measurable_lt hg measurable_const).and ?_)
  refine measurableSet_setOfPred.1 (measurableSet_lt measurable_const ?_)
  have h1 : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ioo (a : ℝ) b ∧ P q.1 q.2} :=
    (measurable_snd (measurableSet_Ioo (a := (a : ℝ)) (b := b))).inter hP
  exact measurable_measure_prodMk_left h1

theorem measurable_bad (ε : ℝ) (i j : Fin k) : Measurable fun t => Bad v α ε i j t := by
  refine measurable_heavy (P := fun t y => y ∈ Ioo 0 2 ∧ ¬Succ v α i j (jt v α y i j t)) ?_
    (measurable_gp i j) ε
  have h1 : Measurable fun q : ℝ × ℝ => jt v α q.2 i j q.1 := by unfold jt; fun_prop
  exact (measurable_snd (measurableSet_Ioo (a := (0 : ℝ)) (b := 2))).inter
    (h1 (measurableSet_succ i j).compl)

theorem bad_add_one (ε : ℝ) (i j : Fin k) (t : ℝ) : Bad v α ε i j (t + 1) ↔ Bad v α ε i j t := by
  simp only [Bad, gp_add_one, jt_add_one, succ_add_one]

theorem measurableSet_heavy (E : Set ℝ) (ε : ℝ) : MeasurableSet (heavy E ε) := by
  have h : heavy E ε = ⋃ (a : ℚ) (b : ℚ)
      (_ : ENNReal.ofReal (ε * (b - a)) < volume (Ioo (a : ℝ) b ∩ E)), Ioo (a : ℝ) b := by
    ext x
    simp only [heavy, mem_iUnion, mem_Ioo, exists_prop]
    exact exists_congr fun a => exists_congr fun b => ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩,
      fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  rw [h]
  exact .iUnion fun a => .iUnion fun b => .iUnion fun _ => measurableSet_Ioo

/-- **Persistence.** For most labels and times the successor is at distance less than `2`, and the two
remain consecutive on nearly all of each interval around the present displacement. -/
theorem prob_bad_le (hv : Function.Injective v) (hk : 3 ≤ k) {κ ε : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hW : ∀ i j t, i ≠ j → Succ v α i j t → gp v α i j t ≤ 2 + κ ^ 6) :
    prob (fun i t => ∃ j, j ≠ i ∧ Succ v α i j t ∧ (2 ≤ gp v α i j t ∨ Bad v α ε i j t))
      ≤ ENNReal.ofReal (κ ^ 6 + 230 * κ / ε) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (0 : ℝ) < k := by linarith
  have mP : ∀ i j : Fin k, Measurable fun t => gp v α i j t < 2 ∧ Bad v α ε i j t := fun i j =>
    (measurable_lt (measurable_gp i j) measurable_const).and (measurable_bad ε i j)
  have mtu : ∀ (b : ℝ) (i j : Fin k), Measurable fun t => chi (gp v α i j t < 1) *
      chi (¬(Succ v α i j t ↔ Succ v α i j (jt v α b i j t))) := fun b i j => by
    refine (measurable_chi' (measurable_lt (measurable_gp i j) measurable_const)).mul
      (measurable_chi' ?_)
    exact ((measurable_succ i j).iff (measurable_succ_jt b i j)).not
  set E : Fin k × Fin k → ℕ → Set ℝ := fun e n => {x | ¬Succ v α e.1 e.2 (br v α e.1 e.2 n x)} with hE
  have mE : ∀ e n, MeasurableSet (E e n) := fun e n =>
    (measurable_br e.1 e.2 n) (measurableSet_succ e.1 e.2).compl
  -- one branch
  have h1 : ∀ e : Fin k × Fin k, e.1 ≠ e.2 → ∀ n,
      ∫⁻ x in Ico (0 : ℝ) k, chi (Succ v α e.1 e.2 (br v α e.1 e.2 n x)) *
        chi (gp v α e.1 e.2 (br v α e.1 e.2 n x) < 2 ∧ Bad v α ε e.1 e.2 (br v α e.1 e.2 n x))
      ≤ ENNReal.ofReal (10 / ε) * ∫⁻ b in Ioo (1 : ℝ) 2, ∫⁻ x in Ico (0 : ℝ) 1,
          chi (¬(x ∈ E e n ↔ b ∈ E e n)) := by
    intro e he n
    set E' := Ioo (0 : ℝ) 2 ∩ E e n with hE'
    have hE't : volume E' ≠ ∞ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ofReal_ne_top)
        (measure_mono (inter_subset_left : E' ⊆ Ioo (0 : ℝ) 2))
    have h2 : ∫⁻ x in Ico (0 : ℝ) k, chi (Succ v α e.1 e.2 (br v α e.1 e.2 n x)) *
        chi (gp v α e.1 e.2 (br v α e.1 e.2 n x) < 2 ∧ Bad v α ε e.1 e.2 (br v α e.1 e.2 n x))
        ≤ volume ((Ioo (0 : ℝ) 2 \ E e n) ∩ heavy E' ε) := by
      set S := (Ioo (0 : ℝ) 2 \ E e n) ∩ heavy E' ε with hS
      have mS : MeasurableSet S := (measurableSet_Ioo.diff (mE e n)).inter (measurableSet_heavy _ _)
      calc _ ≤ ∫⁻ x in Ico (0 : ℝ) k, (S ∪ {0}).indicator 1 x := by
            refine setLIntegral_mono' measurableSet_Ico fun x hx => ?_
            rw [← chi_and]
            by_cases h3 : Succ v α e.1 e.2 (br v α e.1 e.2 n x) ∧
              gp v α e.1 e.2 (br v α e.1 e.2 n x) < 2 ∧ Bad v α ε e.1 e.2 (br v α e.1 e.2 n x)
            swap
            · rw [chi_false h3]; exact zero_le
            rw [chi_true h3]
            obtain ⟨h4, h5, h6⟩ := h3
            rw [gp_br hv he n hx] at h5
            simp only [Bad, gp_br hv he n hx, jt_br hv he n hx] at h6
            have h7 : x ∈ S ∪ {0} := by
              rcases hx.1.eq_or_lt with h8 | h8
              · exact .inr h8.symm
              · exact .inl ⟨⟨⟨h8, h5⟩, not_not.2 h4⟩, h6⟩
            rw [indicator_of_mem h7]; rfl
        _ ≤ volume (S ∪ {0}) := by
            refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
            exact lintegral_indicator_one (mS.union (measurableSet_singleton 0))
        _ ≤ volume S := by
            refine (measure_union_le _ _).trans ?_
            rw [Real.volume_singleton, add_zero]
    have h3 : volume ((Ioo (0 : ℝ) 2 \ E e n) ∩ heavy E' ε) ≤
        ENNReal.ofReal (5 / ε) * min (volume E') (volume (Ioo (0 : ℝ) 2 \ E e n)) := by
      rcases le_total (volume E') (volume (Ioo (0 : ℝ) 2 \ E e n)) with h4 | h4
      · rw [min_eq_left h4]
        exact (measure_mono inter_subset_right).trans (volume_heavy_le hε hE't)
      · rw [min_eq_right h4]
        refine (measure_mono inter_subset_left).trans ?_
        refine le_mul_of_one_le_left zero_le ?_
        rw [one_le_ofReal, one_le_div hε]; linarith
    refine h2.trans (h3.trans ((mul_le_mul_right (min_volume_le (mE e n)) _).trans (le_of_eq ?_)))
    rw [← mul_assoc]
    congr 1
    rw [← ofReal_ofNat, ← ofReal_mul (by positivity)]
    congr 1; ring
  -- the turnover on the branches
  have h2 : ∀ b ∈ Ioo (1 : ℝ) 2, turnover v α b = ENNReal.ofReal (1 / k) *
      ∑ e : Fin k × Fin k, chi (e.1 ≠ e.2) * (ENNReal.ofReal (1 / (k * nb v e.1 e.2)) *
        ∑ n ∈ Finset.range (nb v e.1 e.2), ∫⁻ x in Ico (0 : ℝ) 1,
          chi (¬(x ∈ E e n ↔ b ∈ E e n))) := by
    intro b hb
    unfold turnover
    rw [mean_branch (α := α) hv fun i j t => by
      simp only [gp_add_one, succ_add_one, jt_add_one]]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e.1 = e.2
    · rw [chi_false (not_not.2 he), zero_mul, zero_mul]
    congr 2
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Ico_union_Ico_eq_Ico zero_le_one (by linarith : (1 : ℝ) ≤ k),
      lintegral_union measurableSet_Ico Ico_disjoint_Ico_same]
    have h3 : ∀ x ∈ Ico (1 : ℝ) k, chi (gp v α e.1 e.2 (br v α e.1 e.2 n x) < 1) *
        chi (¬(Succ v α e.1 e.2 (br v α e.1 e.2 n x) ↔
          Succ v α e.1 e.2 (jt v α b e.1 e.2 (br v α e.1 e.2 n x)))) = 0 := fun x hx => by
      rw [gp_br hv he n ⟨by linarith [hx.1], hx.2⟩, chi_false (not_lt.2 hx.1), zero_mul]
    rw [setLIntegral_congr_fun measurableSet_Ico h3, lintegral_zero, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    have hx' : x ∈ Ico (0 : ℝ) k := ⟨hx.1, by linarith [hx.2]⟩
    rw [gp_br hv he n hx', jt_br hv he n hx', chi_true hx.2, one_mul]
    congr 1
    exact propext (not_congr not_iff_not.symm)
  have mF : ∀ e n, Measurable fun b => ∫⁻ x in Ico (0 : ℝ) 1, chi (¬(x ∈ E e n ↔ b ∈ E e n)) := by
    intro e n
    have h3 : Measurable fun q : ℝ × ℝ => chi (¬(q.2 ∈ E e n ↔ q.1 ∈ E e n)) := by
      have h4 := measurableSet_setOfPred.1 (mE e n)
      exact measurable_chi (measurableSet_setOfPred.2
        ((h4.comp measurable_snd).iff (h4.comp measurable_fst)).not)
    exact h3.lintegral_prod_right'
  have h3 : mean (fun i j t => chi (Succ v α i j t) * chi (gp v α i j t < 2 ∧ Bad v α ε i j t))
      ≤ ENNReal.ofReal (10 / ε) * ∫⁻ b in Ioo (1 : ℝ) 2, turnover v α b := by
    rw [mean_branch (α := α) hv fun i j t => by simp only [gp_add_one, succ_add_one, bad_add_one],
      setLIntegral_congr_fun measurableSet_Ioo h2, lintegral_const_mul' _ _ ofReal_ne_top,
      lintegral_finsetSum _ fun e _ => ((Finset.measurable_fun_sum _ fun n _ => mF e n).const_mul
        _).const_mul _, mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases he : e.1 = e.2
    · rw [chi_false (not_not.2 he), zero_mul]; exact zero_le
    rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top one_ne_top (chi_le_one _)),
      lintegral_const_mul' _ _ ofReal_ne_top, lintegral_finsetSum _ fun n _ => mF e n,
      mul_left_comm (ENNReal.ofReal (10 / ε))]
    refine mul_le_mul_right ?_ _
    rw [mul_left_comm (ENNReal.ofReal (10 / ε))]
    refine mul_le_mul_right ?_ _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => h1 e he n
  calc _ ≤ prob (fun i t => (∃ j, j ≠ i ∧ Succ v α i j t ∧ gp v α i j t ∈ Icc 2 (2 + κ ^ 6)) ∨
        ∃ j, j ≠ i ∧ Succ v α i j t ∧ gp v α i j t < 2 ∧ Bad v α ε i j t) := by
        refine prob_mono (.of_forall fun t i ⟨j, h4, h5, h6⟩ => ?_)
        by_cases h7 : 2 ≤ gp v α i j t
        · exact .inl ⟨j, h4, h5, h7, hW i j t h4.symm h5⟩
        · exact .inr ⟨j, h4, h5, not_le.1 h7, h6.resolve_left h7⟩
    _ ≤ ENNReal.ofReal (κ ^ 6) + ENNReal.ofReal (10 / ε) * ENNReal.ofReal (23 * κ) := by
        refine (prob_or_le _ _).trans (add_le_add ?_ ?_)
        · refine (prob_gap_next_le hv (by linarith [pow_pos hκ 6])).trans ?_
          rw [add_sub_cancel_left]
        · rw [← mean_succ_back mP]
          exact h3.trans (mul_le_mul_right (lintegral_turnover_le hv hk hκ hκ1 hW) _)
    _ = _ := by
        rw [← ofReal_mul (by positivity), ← ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end Paper2
