module

public import Paper2UniformShift.Transfer
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! # The window integrals of the numbers of joins and of runners -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

variable {ι : Type*} {v : ι → ℤ} {α : ι → ℝ} {ℓ : ℝ}

/-! ### Measurability and periodicity -/

@[fun_prop]
theorem measurable_disp (i j : ι) : Measurable (disp v α i j) := by
  unfold disp pos
  exact measurable_fract.comp (by fun_prop)

theorem measurable_back (i : ι) : Measurable fun p : ℝ × ℝ => back v α p.2 i p.1 := by
  unfold back pos
  exact measurable_fract.comp (by fun_prop)

theorem measurableSet_succ [Finite ι] (i j : ι) : MeasurableSet {t | Succ v α i j t} := by
  unfold Succ
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (measurable_disp i j) (measurable_disp i m)

theorem disp_add_one (i j : ι) (t : ℝ) : disp v α i j (t + 1) = disp v α i j t := by
  unfold disp pos
  rw [show α j + v j * (t + 1) - (α i + v i * (t + 1))
    = α j + v j * t - (α i + v i * t) + ((v j - v i : ℤ) : ℝ) by push_cast; ring,
    Int.fract_add_intCast]

theorem succ_add_one (i j : ι) (t : ℝ) : Succ v α i j (t + 1) ↔ Succ v α i j t := by
  simp only [Succ, disp_add_one]

theorem disp_eq (i j : ι) (t : ℝ) :
    disp v α i j t = Int.fract (α j - α i + ((v j - v i : ℤ) : ℝ) * t) := by
  unfold disp pos; congr 1; push_cast; ring

/-- The displacement of two runners with different speeds takes a given value at almost no time. -/
theorem ae_disp_ne (hv : Function.Injective v) {i j : ι} (hij : i ≠ j) (c : ℝ) :
    ∀ᵐ t : ℝ, disp v α i j t ≠ c := by
  have hd : (v j : ℝ) - v i ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast fun h => hij (hv h).symm
  have hc : ((fun t : ℝ => pos v α j t - pos v α i t) ⁻¹' range fun n : ℤ => c + n).Countable := by
    refine (countable_range _).preimage_of_injOn fun x _ y _ h => ?_
    simp only [pos] at h
    exact mul_left_cancel₀ hd (by linarith)
  refine (measure_eq_zero_iff_ae_notMem.1 (hc.measure_zero volume)).mono fun t ht h => ht ?_
  refine ⟨⌊pos v α j t - pos v α i t⌋, ?_⟩
  have := Int.floor_add_fract (pos v α j t - pos v α i t)
  simp only [disp] at h
  simp only; linarith

theorem ae_regular [Finite ι] (hv : Function.Injective v) (ℓ : ℝ) :
    ∀ᵐ t : ℝ, Regular v α ℓ t := by
  unfold Regular
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : i = j
  · exact .of_forall fun t h => absurd hij h
  · filter_upwards [ae_disp_ne (α := α) hv hij 0, ae_disp_ne (α := α) hv hij ℓ] with t h1 h2 _
    exact ⟨h1, h2⟩

/-! ### The covering hypothesis -/

/-- Every circle point is within `ℓ` of a runner, at every time. -/
def Covered (v : ι → ℤ) (α : ι → ℝ) (ℓ : ℝ) : Prop :=
  ∀ z t : ℝ, ∃ i, ‖((z - pos v α i t : ℝ) : UnitAddCircle)‖ ≤ ℓ

theorem norm_eq_min (x : ℝ) :
    ‖(x : UnitAddCircle)‖ = min (Int.fract x) (1 - Int.fract x) := by
  rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min]

/-- If the arcs of radius `ℓ` cover the circle at time `t`, consecutive runners are at distance at
most `2ℓ`. -/
theorem disp_le_of_cover {t : ℝ} (H : ∀ z : ℝ, ∃ i, ‖((z - pos v α i t : ℝ) : UnitAddCircle)‖ ≤ ℓ)
    {i j : ι} (hs : Succ v α i j t) : disp v α i j t ≤ 2 * ℓ := by
  by_contra hc
  rw [not_le] at hc
  have dn := fun i j => disp_nonneg (v := v) (α := α) i j t
  have dl := fun i j => disp_lt_one (v := v) (α := α) i j t
  have hℓ : 0 ≤ ℓ := by obtain ⟨m, hm⟩ := H 0; exact (norm_nonneg _).trans hm
  obtain ⟨m, hm⟩ := H (pos v α i t + disp v α i j t / 2)
  rw [norm_eq_min] at hm
  have hfl := Int.floor_add_fract (pos v α m t - pos v α i t)
  by_cases hmi : m = i
  · subst hmi
    rw [add_sub_cancel_left, Int.fract_eq_self.2 ⟨by linarith [dn m j], by linarith [dl m j, dn m j]⟩]
      at hm
    rcases min_le_iff.1 hm with h | h <;> linarith [dl m j]
  -- all other runners are at least as far as `j`
  have h1 : disp v α i j t ≤ disp v α i m t := by
    by_cases hmj : m = j
    · rw [hmj]
    · exact (hs m hmi hmj).le
  have h2 : Int.fract (pos v α i t + disp v α i j t / 2 - pos v α m t)
      = 1 + disp v α i j t / 2 - disp v α i m t := by
    refine fract_eq_of (-⌊pos v α m t - pos v α i t⌋ - 1) ?_ ?_ ?_
    · simp only [disp] at *; push_cast; linarith
    · linarith [dl i m, dn i j]
    · linarith
  rw [h2] at hm
  rcases min_le_iff.1 hm with h | h <;> linarith [dl i m]

/-- Under the covering hypothesis consecutive runners are at distance at most `2ℓ`. -/
theorem Covered.disp_le (H : Covered v α ℓ) {i j : ι} {t : ℝ} (hs : Succ v α i j t) :
    disp v α i j t ≤ 2 * ℓ :=
  disp_le_of_cover (fun z => H z t) hs

/-! ### The two window integrals -/

section
variable [Fintype ι]

/-- The number of joins in a window, as a sum of indicators. -/
theorem joins_card (b z t : ℝ) : ((joins v α ℓ b z t).card : ℝ≥0∞) = ∑ e : ι × ι,
    chi (Join v α ℓ b e.1 e.2 t) * chi (back v α z e.2 t + disp v α e.1 e.2 t < ℓ) := by
  classical
  rw [joins, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_comm, ← chi_and, chi]
  split_ifs <;> simp

theorem win_card (z t : ℝ) :
    ((win v α ℓ z t).card : ℝ≥0∞) = ∑ i, chi (back v α z i t < ℓ) := by
  classical
  rw [win, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [chi]

omit [Fintype ι] in
theorem lintegral_back {y : ℝ} (hy : y ≤ 1) (i : ι) (t : ℝ) :
    ∫⁻ z in I01, chi (back v α z i t < y) = ENNReal.ofReal y := by
  have h := lintegral_arc le_rfl hy (pos v α i t)
  simp only [Int.fract_nonneg, true_and, sub_zero] at h
  exact h

/-- The integral of the number of joins over the window origins. -/
theorem lintegral_joins (hℓ1 : ℓ ≤ 1) (b t : ℝ) :
    ∫⁻ z in I01, ((joins v α ℓ b z t).card : ℝ≥0∞) = ∑ e : ι × ι,
      chi (Join v α ℓ b e.1 e.2 t) * ENNReal.ofReal (ℓ - disp v α e.1 e.2 t) := by
  simp only [joins_card]
  have hm : ∀ i : ι, Measurable fun z => back v α z i t := fun i =>
    (measurable_back i).comp measurable_prodMk_left
  rw [lintegral_finsetSum _ fun e _ => (measurable_chi (measurableSet_lt
    ((hm e.2).add_const _) measurable_const)).const_mul _]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top one_ne_top (chi_le_one _))]
  congr 1
  rw [← lintegral_back (v := v) (α := α) (y := ℓ - disp v α e.1 e.2 t)
    (by linarith [disp_nonneg (v := v) (α := α) e.1 e.2 t]) e.2 t]
  simp only [lt_sub_iff_add_lt]

/-- The mean of `(n - 1)₊` exceeds the measure of the empty windows by `kℓ - 1`. -/
theorem lintegral_win_add (hℓ1 : ℓ ≤ 1) (t : ℝ) :
    (∫⁻ z in I01, (((win v α ℓ z t).card - 1 : ℕ) : ℝ≥0∞)) + 1
      = ENNReal.ofReal (Fintype.card ι * ℓ) + ∫⁻ z in I01, chi (win v α ℓ z t = ∅) := by
  have hm : ∀ i : ι, Measurable fun z => chi (back v α z i t < ℓ) := fun i =>
    measurable_chi (measurableSet_lt ((measurable_back i).comp measurable_prodMk_left)
      measurable_const)
  have hvol : volume I01 = 1 := by simp
  have hcard : ∫⁻ z in I01, ((win v α ℓ z t).card : ℝ≥0∞)
      = ENNReal.ofReal (Fintype.card ι * ℓ) := by
    simp only [win_card]
    rw [lintegral_finsetSum _ fun i _ => hm i]
    simp only [lintegral_back hℓ1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hpt : ∀ z, (((win v α ℓ z t).card - 1 : ℕ) : ℝ≥0∞) + 1
      = ((win v α ℓ z t).card : ℝ≥0∞) + chi (win v α ℓ z t = ∅) := by
    intro z
    rcases (win v α ℓ z t).eq_empty_or_nonempty with h | h
    · simp [h, chi]
    · rw [chi_false h.ne_empty, add_zero, ← Nat.cast_add_one, Nat.sub_add_cancel h.card_pos]
  have hmc : Measurable fun z => ((win v α ℓ z t).card : ℝ≥0∞) := by
    simp only [win_card]; exact Finset.measurable_fun_sum _ fun i _ => hm i
  have h := lintegral_congr (μ := volume.restrict I01) hpt
  rwa [lintegral_add_right _ measurable_const, lintegral_add_left hmc, hcard, lintegral_const,
    Measure.restrict_apply_univ, hvol, one_mul] at h

/-- The windows hold one runner on average, so the mean of `(n - 1)₊` is the measure of the
empty windows. -/
theorem lintegral_win (hℓ : Fintype.card ι * ℓ = 1) (hℓ1 : ℓ ≤ 1) (t : ℝ) :
    ∫⁻ z in I01, (((win v α ℓ z t).card - 1 : ℕ) : ℝ≥0∞)
      = ∫⁻ z in I01, chi (win v α ℓ z t = ∅) := by
  have h := lintegral_win_add (v := v) (α := α) hℓ1 t
  rw [hℓ, ofReal_one, add_comm (1 : ℝ≥0∞)] at h
  exact (ENNReal.add_left_inj one_ne_top).1 h

/-- The empty windows end in the part beyond `ℓ` of the gaps. -/
theorem lintegral_empty_le (hcard : 2 ≤ Fintype.card ι)
    (hℓ : 0 < ℓ) {t : ℝ} (hreg : Regular v α ℓ t) :
    ∫⁻ z in I01, chi (win v α ℓ z t = ∅) ≤ ∑ e : ι × ι,
      chi (e.1 ≠ e.2 ∧ Succ v α e.1 e.2 t) * ENNReal.ofReal (disp v α e.1 e.2 t - ℓ) := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hm : ∀ i : ι, Measurable fun z => back v α z i t := fun i =>
    (measurable_back i).comp measurable_prodMk_left
  have key : ∀ z, chi (win v α ℓ z t = ∅) ≤ ∑ e : ι × ι, chi (e.1 ≠ e.2 ∧ Succ v α e.1 e.2 t) *
      (if ℓ ≤ Int.fract (z - pos v α e.1 t) ∧ Int.fract (z - pos v α e.1 t) < disp v α e.1 e.2 t
        then 1 else 0) := by
    intro z
    by_cases hW : win v α ℓ z t = ∅
    swap
    · rw [chi_false hW]; exact zero_le
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image (fun i => back v α z i t)
      Finset.univ_nonempty
    obtain ⟨q, hq⟩ := exists_ne i
    obtain ⟨j, hji, hs, -⟩ := exists_succ hreg hq
    have h1 : ℓ ≤ back v α z i t := by
      by_contra h
      have : i ∈ win v α ℓ z t := mem_win.2 (not_le.1 h)
      rw [hW] at this; simp at this
    have h2 : back v α z i t < disp v α i j t := by
      by_contra h
      rw [not_lt] at h
      have h0 := lt_of_le_of_ne (disp_nonneg (v := v) (α := α) i j t) (hreg i j hji.symm).1.symm
      have : back v α z j t = back v α z i t - disp v α i j t := by
        have h7 := Int.floor_add_fract (z - pos v α i t)
        have h8 := Int.floor_add_fract (pos v α j t - pos v α i t)
        refine fract_eq_of (⌊z - pos v α i t⌋ - ⌊pos v α j t - pos v α i t⌋) ?_
          (by linarith) (by linarith [back_lt_one (v := v) (α := α) z i t])
        simp only [back, disp]; push_cast; linarith
      linarith [hi j (Finset.mem_univ _)]
    refine le_trans ?_ (Finset.single_le_sum (fun e _ => zero_le) (Finset.mem_univ (i, j)))
    rw [chi_true (⟨hji.symm, hs⟩ : i ≠ j ∧ _), one_mul, ite_eq_left ⟨h1, h2⟩]
    exact chi_le_one _
  refine (lintegral_mono key).trans ?_
  rw [lintegral_finsetSum _ fun e _ => (Measurable.ite ((measurableSet_le measurable_const
    (hm e.1)).inter (measurableSet_lt (hm e.1) measurable_const)) measurable_const
      measurable_const).const_mul _]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top one_ne_top (chi_le_one _)),
    lintegral_arc hℓ.le (disp_lt_one _ _ _).le]

end

end Paper2
