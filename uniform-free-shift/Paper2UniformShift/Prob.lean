module

public import Paper2UniformShift.Scaled
public import Paper2UniformShift.GridLower
import Mathlib.Tactic

/-! # Probabilities for a uniform label and a uniform time

`prob E` is the probability of an event for a uniformly distributed label and an independent uniform
time, and `mean f` is `1 / k` times the sum over the ordered pairs of the integral over one period. The
successor map is a permutation of the labels at almost every time, so events may be moved to
neighbouring runners. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

variable {k : ℕ} {v : Fin k → ℤ} {α : Fin k → ℝ}

/-! ### Measurability -/

theorem lintegral_pairs {f : Fin k → Fin k → ℝ → ℝ≥0∞} (hf : ∀ i j, Measurable (f i j)) :
    ∫⁻ t in I01, ∑ e : Fin k × Fin k, chi (e.1 ≠ e.2) * f e.1 e.2 t = pairSum f := by
  rw [lintegral_finsetSum _ fun e _ => (hf _ _).const_mul _]
  exact Finset.sum_congr rfl fun e _ =>
    lintegral_const_mul' _ _ (ne_top_of_le_ne_top one_ne_top (chi_le_one _))

@[fun_prop]
theorem measurable_jt (b : ℝ) (i j : Fin k) : Measurable (jt v α b i j) := by unfold jt; fun_prop

theorem measurable_succ (i j : Fin k) : Measurable fun t => Succ v α i j t :=
  measurableSet_setOfPred.1 (measurableSet_succ i j)

theorem measurable_succ_jt (b : ℝ) (i j : Fin k) :
    Measurable fun t => Succ v α i j (jt v α b i j t) :=
  (measurable_succ i j).comp (measurable_jt b i j)

theorem measurable_lt {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun t => f t < g t := measurableSet_setOfPred.1 (measurableSet_lt hf hg)

theorem measurable_le {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun t => f t ≤ g t := measurableSet_setOfPred.1 (measurableSet_le hf hg)

@[fun_prop]
theorem measurable_chi' {P : ℝ → Prop} (h : Measurable P) : Measurable fun t => chi (P t) :=
  measurable_chi (measurableSet_setOfPred.2 h)

theorem measurable_chi_succ (i j : Fin k) : Measurable fun t => chi (Succ v α i j t) :=
  measurable_chi' (measurable_succ i j)

theorem measurable_chi_jt (b : ℝ) (i j : Fin k) :
    Measurable fun t => chi (Succ v α i j (jt v α b i j t)) :=
  measurable_chi' (measurable_succ_jt b i j)

theorem lintegral_chi {P : ℝ → Prop} (h : Measurable P) (μ : Measure ℝ) :
    ∫⁻ t, chi (P t) ∂μ = μ {t | P t} := by
  rw [← lintegral_indicator_one (measurableSet_setOfPred.2 h)]
  refine lintegral_congr fun t => ?_
  by_cases ht : P t
  · rw [chi_true ht, indicator_of_mem (show t ∈ {t | P t} from ht)]; rfl
  · rw [chi_false ht, indicator_of_notMem (show t ∉ {t | P t} from ht)]

theorem chi_mono {P Q : Prop} (h : P → Q) : chi P ≤ chi Q := by
  by_cases hP : P
  · rw [chi_true hP, chi_true (h hP)]
  · rw [chi_false hP]; exact zero_le

/-! ### Probabilities -/

/-- The probability of an event for a uniform label and a uniform time. -/
def prob (E : Fin k → ℝ → Prop) : ℝ≥0∞ := ENNReal.ofReal (1 / k) * ∑ j, vol01 {t | E j t}

/-- `1 / k` times the sum over the pairs of different labels of the integral over the times. -/
def mean (f : Fin k → Fin k → ℝ → ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (1 / k) * pairSum f

theorem prob_mono {E F : Fin k → ℝ → Prop} (h : ∀ᵐ t ∂vol01, ∀ i, E i t → F i t) :
    prob E ≤ prob F := by
  refine mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _
  exact measure_mono_ae (s := {t | E i t}) (t := {t | F i t}) (h.mono fun t ht => ht i)

theorem prob_or_le (E F : Fin k → ℝ → Prop) :
    prob (fun i t => E i t ∨ F i t) ≤ prob E + prob F := by
  unfold prob
  rw [← mul_add, ← Finset.sum_add_distrib]
  gcongr with i
  exact measure_union_le (μ := vol01) {t | E i t} {t | F i t}

theorem prob_const (S : Finset (Fin k)) :
    prob (fun i _ => i ∈ S) = ENNReal.ofReal (S.card / k) := by
  classical
  unfold prob
  have h : ∀ i : Fin k, vol01 {_t | i ∈ S} = if i ∈ S then 1 else 0 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi]
  simp only [h, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← ofReal_natCast, ← ofReal_mul (by positivity)]
  congr 1; ring

theorem prob_le_one (E : Fin k → ℝ → Prop) : prob E ≤ 1 := by
  have h := prob_mono (E := E) (F := fun i _ => i ∈ Finset.univ)
    (.of_forall fun t i _ => Finset.mem_univ i)
  rw [prob_const, Finset.card_univ, Fintype.card_fin] at h
  exact h.trans (ofReal_le_one.2 (div_self_le_one _))

theorem prob_ne_top (E : Fin k → ℝ → Prop) : prob E ≠ ∞ :=
  ne_top_of_le_ne_top one_ne_top (prob_le_one E)

theorem mean_mono {f g : Fin k → Fin k → ℝ → ℝ≥0∞}
    (h : ∀ i j, i ≠ j → ∀ᵐ t ∂vol01, f i j t ≤ g i j t) : mean f ≤ mean g := by
  unfold mean pairSum
  refine mul_le_mul_right (Finset.sum_le_sum fun e _ => ?_) _
  by_cases he : e.1 = e.2
  · rw [chi_false (not_not.2 he), zero_mul, zero_mul]
  · exact mul_le_mul_right (lintegral_mono_ae (h _ _ he)) _

theorem mean_congr {f g : Fin k → Fin k → ℝ → ℝ≥0∞} (h : ∀ i j, i ≠ j → ∀ t, f i j t = g i j t) :
    mean f = mean g :=
  le_antisymm (mean_mono fun i j hij => .of_forall fun t => (h i j hij t).le)
    (mean_mono fun i j hij => .of_forall fun t => (h i j hij t).ge)

theorem mean_add {f g : Fin k → Fin k → ℝ → ℝ≥0∞} (hf : ∀ i j, Measurable (f i j)) :
    mean (fun i j t => f i j t + g i j t) = mean f + mean g := by
  unfold mean pairSum
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [lintegral_add_left (hf _ _), mul_add]

theorem mean_const_mul {f : Fin k → Fin k → ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞) :
    mean (fun i j t => c * f i j t) = c * mean f := by
  unfold mean pairSum
  simp only [lintegral_const_mul' _ _ hc, mul_left_comm _ c, ← Finset.mul_sum]

/-! ### The successor permutation -/

theorem ae_reg (hv : Function.Injective v) (ℓ : ℝ) : ∀ᵐ t ∂vol01, Regular v α ℓ t :=
  ae_restrict_of_ae (ae_regular hv ℓ)

theorem exists_pred {ℓ t : ℝ} (hreg : Regular v α ℓ t) {p q : Fin k} (hpq : q ≠ p) :
    ∃ r, r ≠ p ∧ Succ v α r p t ∧ ∀ m, m ≠ p → disp v α r p t ≤ disp v α m p t := by
  have hreg' : Regular (fun a => -v a) (fun a => -α a) (1 - ℓ) t := by
    intro i j hij
    rw [disp_reflect]
    exact ⟨(hreg j i hij.symm).1, fun h => (hreg i j hij).2 (by
      rw [disp_comm (hreg j i hij.symm).1]; linarith)⟩
  obtain ⟨r, h1, h2, h3⟩ := exists_succ hreg' hpq
  refine ⟨r, h1, succ_reflect.1 h2, fun m hm => ?_⟩
  simpa only [disp_reflect] using h3 m hm

/-- An event for a consecutive pair, counted by its back runner. -/
theorem mean_succ_back {P : Fin k → Fin k → ℝ → Prop}
    (hP : ∀ i j, Measurable (P i j)) :
    mean (fun i j t => chi (Succ v α i j t) * chi (P i j t))
      = prob (fun i t => ∃ j, j ≠ i ∧ Succ v α i j t ∧ P i j t) := by
  have hm : ∀ i j, Measurable fun t => chi (Succ v α i j t) * chi (P i j t) := fun i j =>
    (measurable_chi_succ i j).mul (measurable_chi' (hP i j))
  have hE : ∀ i, Measurable fun t => ∃ j, j ≠ i ∧ Succ v α i j t ∧ P i j t := fun i =>
    Measurable.exists fun j => measurable_const.and ((measurable_succ i j).and (hP i j))
  unfold mean prob
  rw [← lintegral_pairs hm]
  simp only [← lintegral_chi (hE _)]
  rw [← lintegral_finsetSum _ fun i _ => measurable_chi' (hE i)]
  congr 1
  refine lintegral_congr fun t => ?_
  rw [Fintype.sum_prod_type (fun e : Fin k × Fin k =>
    chi (e.1 ≠ e.2) * (chi (Succ v α e.1 e.2 t) * chi (P e.1 e.2 t)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ∃ j, j ≠ i ∧ Succ v α i j t ∧ P i j t
  · rw [chi_true h]
    obtain ⟨j, h1, h2, h3⟩ := h
    rw [Finset.sum_eq_single j, chi_true h1.symm, chi_true h2, chi_true h3, one_mul, one_mul]
    · intro m _ hmj
      by_cases hmi : i = m
      · rw [chi_false (not_not.2 hmi), zero_mul]
      · rw [chi_false (P := Succ v α i m t) (fun h => hmj (h.unique h2 (Ne.symm hmi) h1)),
          zero_mul, mul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  · rw [chi_false h]
    refine Finset.sum_eq_zero fun j _ => ?_
    push Not at h
    by_cases h1 : i = j
    · rw [chi_false (not_not.2 h1), zero_mul]
    by_cases h2 : Succ v α i j t
    · rw [chi_false (h j (Ne.symm h1) h2), mul_zero, mul_zero]
    · rw [chi_false h2, zero_mul, mul_zero]

/-- An event for a consecutive pair, counted by its front runner. -/
theorem mean_succ_front {P : Fin k → Fin k → ℝ → Prop}
    (hP : ∀ i j, Measurable (P i j)) :
    mean (fun i j t => chi (Succ v α i j t) * chi (P i j t))
      = prob (fun j t => ∃ i, i ≠ j ∧ Succ v α i j t ∧ P i j t) := by
  have h := mean_succ_back (v := fun a => -v a) (α := fun a => -α a) (P := fun i j => P j i) fun i j => hP j i
  simp only [succ_reflect] at h
  rw [← h]
  unfold mean pairSum
  congr 1
  refine Finset.sum_equiv (Equiv.prodComm _ _) (by simp) fun e _ => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, ne_comm]

/-- An event may be replaced by a measurable one with the same probability. -/
theorem exists_measurable_event (E : Fin k → ℝ → Prop) : ∃ F : Fin k → ℝ → Prop,
    (∀ i, Measurable (F i)) ∧ (∀ i t, E i t → F i t) ∧ prob F = prob E := by
  refine ⟨fun i t => t ∈ toMeasurable vol01 {t | E i t}, fun i => ?_, fun i t h =>
    subset_toMeasurable _ _ h, ?_⟩
  · exact measurableSet_setOfPred.1 (measurableSet_toMeasurable _ _)
  · unfold prob
    congr 1
    exact Finset.sum_congr rfl fun i _ => measure_toMeasurable _

/-- **Moving an event to the successor.** -/
theorem prob_next_le (E : Fin k → ℝ → Prop) :
    prob (fun i t => ∃ m, m ≠ i ∧ Succ v α i m t ∧ E m t) ≤ prob E := by
  obtain ⟨F, hF, hEF, hp⟩ := exists_measurable_event E
  calc _ ≤ prob (fun i t => ∃ m, m ≠ i ∧ Succ v α i m t ∧ F m t) :=
        prob_mono (.of_forall fun t i ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, hEF m t h3⟩)
    _ = prob (fun m t => ∃ i, i ≠ m ∧ Succ v α i m t ∧ F m t) := by
        rw [← mean_succ_back (P := fun _ m t => F m t) fun _ m => hF m,
          mean_succ_front (P := fun _ m t => F m t) fun _ m => hF m]
    _ ≤ prob F := prob_mono (.of_forall fun t m ⟨i, _, _, h⟩ => h)
    _ = prob E := hp

/-- **Moving an event to the predecessor.** -/
theorem prob_prev_le (E : Fin k → ℝ → Prop) :
    prob (fun i t => ∃ m, m ≠ i ∧ Succ v α m i t ∧ E m t) ≤ prob E := by
  have h := prob_next_le (v := fun a => -v a) (α := fun a => -α a) E
  simpa only [succ_reflect] using h

/-- **Lemma 2.1 (b).** The probability that a label lies in `S` and that a runner with its label in `S'`
is at a displacement between `a` and `b`. -/
theorem prob_near_le (hv : Function.Injective v) (S S' : Finset (Fin k)) (a b : ℝ) :
    prob (fun i t => i ∈ S ∧ ∃ m ∈ S', m ≠ i ∧ gp v α i m t ∈ Icc a b)
      ≤ ENNReal.ofReal (S.card / k * (S'.card / k) * (b - a)) := by
  classical
  have h1 : ∀ i : Fin k, vol01 {t | i ∈ S ∧ ∃ m ∈ S', m ≠ i ∧ gp v α i m t ∈ Icc a b}
      ≤ if i ∈ S then S'.card * ENNReal.ofReal ((b - a) / k) else 0 := by
    intro i
    by_cases hi : i ∈ S
    swap
    · simp [hi]
    simp only [hi, true_and, ite_true]
    have hsub : {t | ∃ m ∈ S', m ≠ i ∧ gp v α i m t ∈ Icc a b}
        ⊆ ⋃ m ∈ S', {t | m ≠ i ∧ gp v α i m t ∈ Icc a b} := by
      rintro t ⟨m, h1, h2⟩
      exact mem_iUnion₂.2 ⟨m, h1, h2⟩
    calc _ ≤ vol01 (⋃ m ∈ S', {t | m ≠ i ∧ gp v α i m t ∈ Icc a b}) := measure_mono hsub
      _ ≤ ∑ m ∈ S', vol01 {t | m ≠ i ∧ gp v α i m t ∈ Icc a b} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _m ∈ S', ENNReal.ofReal ((b - a) / k) := by
          refine Finset.sum_le_sum fun m _ => ?_
          by_cases hm : m = i
          · simp [hm]
          · simp only [ne_eq, hm, not_false_eq_true, true_and]
            exact volume_gp_mem_le hv (Ne.symm hm) a b
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  unfold prob
  refine (mul_le_mul_right (Finset.sum_le_sum fun i _ => h1 i) _).trans ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← ofReal_natCast,
    ← ofReal_natCast, ← ofReal_mul (by positivity), ← ofReal_mul (by positivity),
    ← ofReal_mul (by positivity)]
  exact ofReal_le_ofReal (le_of_eq (by ring))

end Paper2
