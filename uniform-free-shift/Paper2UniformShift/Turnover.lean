module

public import Paper2UniformShift.Deficit
import Mathlib.Tactic

/-! # Few pairs change between short gaps and joins

For a fixed length `b` the joins and the short gaps are compared at the front runner of each pair. The
total numbers and the total lengths of both kinds of pairs agree up to the deficit of the window
inequality, so most short gaps are joins and conversely. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

variable {k : ℕ} {v : Fin k → ℤ} {α : Fin k → ℝ}

/-! ### Moments of the gap density -/

theorem mean_succ (hv : Function.Injective v) (hk : 0 < k) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    mean (fun i j t => chi (Succ v α i j t) * φ (gp v α i j t))
      = ∫⁻ x in Ico (0 : ℝ) k, dens v α x * φ x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [mean, pairSum_succ hv hφ, ← mul_assoc, ← ofReal_mul (by positivity),
    one_div_mul_cancel hk'.ne', ofReal_one, one_mul]

theorem mean_join (hv : Function.Injective v) (hk : 0 < k) (b : ℝ) (φ : ℝ → ℝ≥0∞) :
    mean (fun i j t => chi (Succ v α i j (jt v α b i j t)) * φ (gp v α i j t))
      = dens v α b * ∫⁻ x in Ico (0 : ℝ) k, φ x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [mean, pairSum_join hv, ← mul_assoc, ← ofReal_mul (by positivity),
    one_div_mul_cancel hk'.ne', ofReal_one, one_mul]

theorem exists_ne_of_two_le (hk : 2 ≤ k) (i : Fin k) : ∃ j, j ≠ i := by
  have : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.1 (by rw [Fintype.card_fin]; omega)
  exact exists_ne i

theorem lintegral_dens (hv : Function.Injective v) (hk : 2 ≤ k) :
    ∫⁻ x in Ico (0 : ℝ) k, dens v α x = 1 := by
  have h1 := mean_succ (α := α) hv (by omega) (φ := fun _ => 1) measurable_const
  simp only [mul_one] at h1
  have h2 := mean_succ_back (v := v) (α := α) (P := fun _ _ _ => True) fun _ _ => measurable_const
  simp only [chi_true trivial, mul_one, and_true] at h2
  rw [← h1, h2]
  refine le_antisymm (prob_le_one _) ?_
  have h3 := prob_mono (E := fun i _ => i ∈ Finset.univ)
    (F := fun (i : Fin k) t => ∃ j, j ≠ i ∧ Succ v α i j t) ((ae_reg hv 0).mono fun t ht i _ => by
      obtain ⟨j, hj⟩ := exists_ne_of_two_le hk i
      obtain ⟨r, h1, h2, -⟩ := exists_succ ht hj
      exact ⟨r, h1, h2⟩)
  rwa [prob_const, Finset.card_univ, Fintype.card_fin, div_self (by positivity), ofReal_one] at h3

/-- The mean gap is at least `1`. -/
theorem one_le_lintegral_dens (hv : Function.Injective v) (hk : 2 ≤ k) :
    1 ≤ ∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm : ∀ i j, Measurable fun t => chi (Succ v α i j t) * ENNReal.ofReal (gp v α i j t) :=
    fun i j => (measurable_chi_succ i j).mul (by fun_prop)
  rw [← mean_succ (α := α) hv (by omega) (φ := ENNReal.ofReal) (by fun_prop), mean,
    ← lintegral_pairs hm]
  have h1 : ENNReal.ofReal k ≤ ∫⁻ t in I01, ∑ e : Fin k × Fin k, chi (e.1 ≠ e.2) *
      (chi (Succ v α e.1 e.2 t) * ENNReal.ofReal (gp v α e.1 e.2 t)) := by
    calc ENNReal.ofReal k = ∫⁻ _t in I01, ENNReal.ofReal k := by simp
      _ ≤ _ := by
        refine lintegral_mono_ae ((ae_reg (α := α) hv 0).mono fun t ht => ?_)
        obtain ⟨σ, hσ, h1⟩ := exists_succ_map ht (by simpa using hk)
        rw [Fintype.sum_prod_type (fun e : Fin k × Fin k => chi (e.1 ≠ e.2) *
          (chi (Succ v α e.1 e.2 t) * ENNReal.ofReal (gp v α e.1 e.2 t)))]
        calc ENNReal.ofReal k ≤ ENNReal.ofReal (∑ i, gp v α i (σ i) t) := by
              refine ofReal_le_ofReal ?_
              simp only [gp, ← Finset.mul_sum]
              nlinarith
          _ ≤ ∑ i, ENNReal.ofReal (gp v α i (σ i) t) :=
              Finset.le_sum_of_subadditive _ ofReal_zero.le (fun _ _ => ofReal_add_le) _ _
          _ ≤ _ := by
              refine Finset.sum_le_sum fun i _ => ?_
              refine le_trans (le_of_eq ?_)
                (Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ (σ i)))
              rw [chi_true (hσ i).1.symm, chi_true (hσ i).2, one_mul, one_mul]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 / k) * ENNReal.ofReal k := by
        rw [← ofReal_mul (by positivity), one_div_mul_cancel hk'.ne', ofReal_one]
    _ ≤ _ := by gcongr

theorem prob_gap_next_le (hv : Function.Injective v) {a b : ℝ} (hab : a ≤ b) :
    prob (fun i t => ∃ j, j ≠ i ∧ Succ v α i j t ∧ gp v α i j t ∈ Icc a b)
      ≤ ENNReal.ofReal (b - a) := by
  calc _ ≤ _ := prob_mono (.of_forall fun t i ⟨j, h1, _, h3⟩ =>
        (⟨Finset.mem_univ i, j, Finset.mem_univ j, h1, h3⟩ :
          i ∈ Finset.univ ∧ ∃ m ∈ Finset.univ, m ≠ i ∧ gp v α i m t ∈ Icc a b))
    _ ≤ _ := prob_near_le hv _ _ a b
    _ ≤ _ := by
        refine ofReal_le_ofReal ?_
        rw [Finset.card_univ, Fintype.card_fin]
        have h1 : (k : ℝ) / k ≤ 1 := div_self_le_one _
        have h2 : (0 : ℝ) ≤ k / k := by positivity
        have h3 : 0 ≤ b - a := by linarith
        calc (k : ℝ) / k * (k / k) * (b - a) ≤ 1 * 1 * (b - a) := by gcongr
          _ = b - a := by ring

theorem prob_gap_prev_le (hv : Function.Injective v) {a b : ℝ} (hab : a ≤ b) :
    prob (fun j t => ∃ i, i ≠ j ∧ Succ v α i j t ∧ gp v α i j t ∈ Icc a b)
      ≤ ENNReal.ofReal (b - a) := by
  have hm : ∀ i j : Fin k, Measurable fun t => gp v α i j t ∈ Icc a b := fun i j =>
    (measurable_le measurable_const (measurable_gp i j)).and
      (measurable_le (measurable_gp i j) measurable_const)
  rw [← mean_succ_front hm, mean_succ_back hm]
  exact prob_gap_next_le hv hab

/-! ### The comparison at the front runner -/

variable (v α) in
/-- `(i, j)` is a join of length less than `1` for the length `b`. -/
def Jn (b : ℝ) (i j : Fin k) (t : ℝ) : Prop := Succ v α i j (jt v α b i j t) ∧ gp v α i j t < 1

variable (v α) in
/-- The predecessor of `j` is close but no join ends at `j`. -/
def NoJoin (b : ℝ) (j : Fin k) (t : ℝ) : Prop :=
  ∃ i, i ≠ j ∧ Succ v α i j t ∧ gp v α i j t < 1 ∧ ∀ m, m ≠ j → ¬Jn v α b m j t

variable (v α) in
/-- A join ends at `j`, the predecessor of `j` is close but not joined to `j`, and the gap before it is
at least `κ`. -/
def Skip (b κ : ℝ) (j : Fin k) (t : ℝ) : Prop :=
  ∃ i, i ≠ j ∧ Succ v α i j t ∧ gp v α i j t < 1 ∧ ¬Jn v α b i j t ∧ (∃ m, m ≠ j ∧ Jn v α b m j t) ∧
    ∀ l, l ≠ i → Succ v α l i t → κ ≤ gp v α l i t

theorem measurable_Jn (b : ℝ) (i j : Fin k) : Measurable fun t => Jn v α b i j t :=
  (measurable_succ_jt b i j).and (measurable_lt (measurable_gp i j) measurable_const)

theorem measurable_noJoin (b : ℝ) (j : Fin k) : Measurable fun t => NoJoin v α b j t :=
  Measurable.exists fun i => measurable_const.and ((measurable_succ i j).and
    ((measurable_lt (measurable_gp i j) measurable_const).and
      (Measurable.forall fun m => measurable_const.imp (measurable_Jn b m j).not)))

theorem measurable_skip (b κ : ℝ) (j : Fin k) : Measurable fun t => Skip v α b κ j t :=
  Measurable.exists fun i => measurable_const.and ((measurable_succ i j).and
    ((measurable_lt (measurable_gp i j) measurable_const).and ((measurable_Jn b i j).not.and
      ((Measurable.exists fun m => measurable_const.and (measurable_Jn b m j)).and
        (Measurable.forall fun l => measurable_const.imp ((measurable_succ l i).imp
          (measurable_le measurable_const (measurable_gp l i))))))))

/-- The length of a short pair. -/
def short (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal x * chi (x < 1)

@[fun_prop]
theorem measurable_short : Measurable short := by
  unfold short
  exact (by fun_prop : Measurable ENNReal.ofReal).mul
    (measurable_chi (measurableSet_lt measurable_id measurable_const))

/-- Runner `m` is behind the predecessor `i` of `j`. -/
theorem gp_eq_add_of_succ {i j m : Fin k} {t : ℝ} (hreg : Regular v α 0 t) (hs : Succ v α i j t)
    (hmi : m ≠ i) (hmj : m ≠ j) :
    gp v α m j t = gp v α m i t + gp v α i j t := by
  have h2 : 0 < gp v α m i t := lt_of_le_of_ne (gp_nonneg _ _ _)
    (gp_ne_zero (hreg _ _ hmi).1).symm
  have h3 : gp v α i j t < gp v α m j t := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · exact hs.false_of_lift' (lift_gp m j t) (lt_of_le_of_ne (gp_nonneg _ _ _)
        (gp_ne_zero (hreg _ _ hmj).1).symm) h
    · have h4 := (lift_gp (v := v) (α := α) m j t).add (lift_gp i j t).neg
      rw [h, add_neg_cancel] at h4
      have h5 := h4.eq_gp le_rfl (card_pos_of i)
      linarith
  have h4 := (lift_gp (v := v) (α := α) m j t).add (lift_gp i j t).neg
  have h5 := h4.eq_gp (by linarith) (by
    have h6 := gp_lt (v := v) (α := α) m j t
    have h7 := gp_nonneg (v := v) (α := α) i j t
    linarith)
  linarith

theorem front_ineq (hk : 2 ≤ k) {b κ t : ℝ} (hκ : 0 ≤ κ) (hreg : Regular v α 0 t) (j : Fin k) :
    ∑ i, chi (i ≠ j) * (chi (Succ v α i j t) * short (gp v α i j t))
        + ENNReal.ofReal κ * chi (Skip v α b κ j t)
      ≤ ∑ i, chi (i ≠ j) * (chi (Succ v α i j (jt v α b i j t)) * short (gp v α i j t))
        + chi (NoJoin v α b j t) := by
  obtain ⟨q, hq⟩ := exists_ne_of_two_le hk j
  obtain ⟨i, hij, hs, hmin⟩ := exists_pred hreg hq
  rw [Finset.sum_eq_single i, chi_true hij, chi_true hs, one_mul, one_mul]
  rotate_left
  · intro m _ hmi
    by_cases hmj : m = j
    · rw [chi_false (not_not.2 hmj), zero_mul]
    · rw [chi_false (P := Succ v α m j t) (fun h => hmi (h.unique' hs hmj hij)), zero_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h
  by_cases h1 : gp v α i j t < 1
  swap
  · have : ¬Skip v α b κ j t := fun ⟨i', h2, h3, h4, _⟩ => h1 (by rwa [h3.unique' hs h2 hij] at h4)
    rw [short, chi_false h1, chi_false this]; simp
  rw [short, chi_true h1, mul_one]
  by_cases h2 : ∃ m, m ≠ j ∧ Jn v α b m j t
  swap
  · have h3 : NoJoin v α b j t := ⟨i, hij, hs, h1, fun m hm h => h2 ⟨m, hm, h⟩⟩
    have h4 : ¬Skip v α b κ j t := fun ⟨_, _, _, _, _, h, _⟩ => h2 h
    rw [chi_true h3, chi_false h4, mul_zero, add_zero]
    exact (ofReal_le_one.2 h1.le).trans le_add_self
  refine le_trans ?_ le_self_add
  have hterm : ∀ m, m ≠ j → Jn v α b m j t → ENNReal.ofReal (gp v α m j t)
      ≤ ∑ i, chi (i ≠ j) * (chi (Succ v α i j (jt v α b i j t)) * short (gp v α i j t)) := by
    intro m hm h
    refine le_trans (le_of_eq ?_)
      (Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_univ m))
    rw [chi_true hm, chi_true h.1, short, chi_true h.2, one_mul, one_mul, mul_one]
  by_cases h3 : Jn v α b i j t
  · have h4 : ¬Skip v α b κ j t := fun ⟨i', h5, h6, _, h7, _⟩ => h7 (by rwa [h6.unique' hs h5 hij])
    rw [chi_false h4, mul_zero, add_zero]
    exact hterm i hij h3
  obtain ⟨m, hm, hJ⟩ := h2
  have hmi : m ≠ i := by rintro rfl; exact h3 hJ
  have h5 := gp_eq_add_of_succ hreg hs hmi hm
  refine le_trans ?_ (hterm m hm hJ)
  by_cases h6 : Skip v α b κ j t
  · obtain ⟨i', h7, h8, -, -, -, h9⟩ := h6
    rw [h8.unique' hs h7 hij] at h9
    obtain ⟨l, hl, hls, hlmin⟩ := exists_pred hreg hmi
    have h10 := h9 l hl hls
    have h11 : gp v α l i t ≤ gp v α m i t :=
      mul_le_mul_of_nonneg_left (hlmin m hmi) (Nat.cast_nonneg _)
    calc _ ≤ ENNReal.ofReal (gp v α i j t) + ENNReal.ofReal κ * 1 := by
          gcongr; exact chi_le_one _
      _ = ENNReal.ofReal (gp v α i j t + κ) := by
          rw [mul_one, ofReal_add (gp_nonneg _ _ _) hκ]
      _ ≤ _ := ofReal_le_ofReal (by linarith)
  · rw [chi_false h6, mul_zero, add_zero]
    exact ofReal_le_ofReal (by linarith [gp_nonneg (v := v) (α := α) m i t])

theorem lintegral_short (hk : 1 ≤ k) : ∫⁻ x in Ico (0 : ℝ) k, short x = ENNReal.ofReal (1 / 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ∫⁻ x in Ico (0 : ℝ) k, short x = ∫⁻ x in Ico (0 : ℝ) 1, ENNReal.ofReal x := by
    rw [← Ico_union_Ico_eq_Ico zero_le_one hk', lintegral_union measurableSet_Ico
      Ico_disjoint_Ico_same, setLIntegral_congr_fun (s := Ico 1 (k : ℝ)) (g := fun _ => 0)
        measurableSet_Ico fun x hx => ?_, lintegral_zero, add_zero]
    · refine setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
      simp only [short, chi_true hx.2, mul_one]
    · simp only [short, chi_false (not_lt.2 hx.1), mul_zero]
  have h2 := (Measure.measurePreserving_sub_left volume (1 : ℝ)).setLIntegral_comp_emb
    (MeasurableEquiv.subLeft 1).measurableEmbedding ENNReal.ofReal (Ioc 0 1)
  have h3 : (fun x : ℝ => 1 - x) '' Ioc 0 1 = Ico 0 1 := by
    rw [image_const_sub_Ioc]; norm_num
  rw [h1, ← h3]
  refine h2.symm.trans ?_
  have h4 := lintegral_tent (c := 1) (d := 1) zero_le_one le_rfl
  rw [setLIntegral_congr Ico_ae_eq_Ioc] at h4
  rw [one_pow] at h4
  exact h4

theorem lintegral_chi_lt_one (hk : 1 ≤ k) : ∫⁻ x in Ico (0 : ℝ) k, chi (x < 1) = 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [lintegral_chi (P := fun x => x < 1) (measurable_lt measurable_id measurable_const),
    Measure.restrict_apply (measurableSet_lt measurable_id measurable_const :
      MeasurableSet {x : ℝ | x < 1})]
  have : {x : ℝ | x < 1} ∩ Ico (0 : ℝ) k = Ico 0 1 := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Ico, sub_zero, ofReal_one]

theorem pairSum_front {f : Fin k → Fin k → ℝ → ℝ≥0∞} (hf : ∀ i j, Measurable (f i j)) :
    pairSum f = ∫⁻ t in I01, ∑ j, ∑ i, chi (i ≠ j) * f i j t := by
  rw [← lintegral_pairs hf]
  exact lintegral_congr fun t =>
    Fintype.sum_prod_type_right fun e : Fin k × Fin k => chi (e.1 ≠ e.2) * f e.1 e.2 t

/-- The lengths of the short gaps and of the joins, compared over all front runners. -/
theorem front_total (hv : Function.Injective v) (hk : 2 ≤ k) {b κ : ℝ} (hκ : 0 ≤ κ) :
    (∫⁻ x in Ico (0 : ℝ) k, dens v α x * short x) + ENNReal.ofReal κ * prob (Skip v α b κ)
      ≤ dens v α b * ENNReal.ofReal (1 / 2) + prob (NoJoin v α b) := by
  have m1 : ∀ i j, Measurable fun t => chi (Succ v α i j t) * short (gp v α i j t) :=
    fun i j => (measurable_chi_succ i j).mul (by fun_prop)
  have m2 : ∀ i j, Measurable fun t => chi (Succ v α i j (jt v α b i j t)) * short (gp v α i j t) :=
    fun i j => (measurable_chi_jt b i j).mul (by fun_prop)
  have m1' : Measurable fun t => ∑ j, ∑ i, chi (i ≠ j) *
      (chi (Succ v α i j t) * short (gp v α i j t)) := Finset.measurable_fun_sum _ fun j _ =>
    Finset.measurable_fun_sum _ fun i _ => (m1 i j).const_mul _
  have m2' : Measurable fun t => ∑ j, ∑ i, chi (i ≠ j) *
      (chi (Succ v α i j (jt v α b i j t)) * short (gp v α i j t)) :=
    Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun i _ =>
      (m2 i j).const_mul _
  have m3 : ∀ j, Measurable fun t => chi (Skip v α b κ j t) := fun j =>
    measurable_chi' (measurable_skip b κ j)
  have m4 : ∀ j, Measurable fun t => chi (NoJoin v α b j t) := fun j =>
    measurable_chi' (measurable_noJoin b j)
  have h1 := lintegral_mono_ae ((ae_reg (α := α) hv 0).mono fun t ht =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => front_ineq hk (b := b) hκ ht j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  simp only [Finset.mul_sum] at h1
  rw [lintegral_add_left m1', lintegral_add_left m2', ← pairSum_front m1, ← pairSum_front m2,
    lintegral_finsetSum _ fun j _ => (m3 j).const_mul _, lintegral_finsetSum _ fun j _ => m4 j] at h1
  simp only [lintegral_const_mul' _ _ ofReal_ne_top] at h1
  rw [← lintegral_short (k := k) (by omega), ← mean_succ hv (by omega) measurable_short,
    ← mean_join hv (by omega)]
  simp only [prob, mean, ← lintegral_chi (measurable_skip b κ _),
    ← lintegral_chi (measurable_noJoin b _)]
  calc _ = ENNReal.ofReal (1 / k) * (pairSum (fun i j t => chi (Succ v α i j t) *
          short (gp v α i j t)) + ∑ j, ENNReal.ofReal κ * ∫⁻ t in I01, chi (Skip v α b κ j t)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_right h1 _
    _ = _ := by ring

theorem prob_noJoin_le (hv : Function.Injective v) {b e : ℝ} (he : 0 ≤ e) :
    prob (NoJoin v α b) ≤ prob (Loose v α 1 e b) + ENNReal.ofReal e + ENNReal.ofReal e := by
  have h1 := prob_gap_prev_le (α := α) hv (a := 1 - e) (b := 1) (by linarith)
  have h2 := prob_gap_next_le (α := α) hv (a := 0) (b := e) he
  rw [_root_.sub_sub_cancel] at h1
  rw [sub_zero] at h2
  calc _ ≤ prob (fun j t => (Loose v α 1 e b j t ∨
          ∃ i, i ≠ j ∧ Succ v α i j t ∧ gp v α i j t ∈ Icc (1 - e) 1) ∨
          ∃ l, l ≠ j ∧ Succ v α j l t ∧ gp v α j l t ∈ Icc 0 e) := by
        refine prob_mono (.of_forall fun t j ⟨i, h1, h2, h3, h4⟩ => ?_)
        by_cases h5 : ∃ l, l ≠ j ∧ Succ v α j l t ∧ gp v α j l t ∈ Icc 0 e
        · exact .inr h5
        by_cases h6 : 1 - e ≤ gp v α i j t
        · exact .inl (.inr ⟨i, h1, h2, h6, h3.le⟩)
        refine .inl (.inl ⟨⟨i, h1, h2, not_le.1 h6⟩, fun l h7 h8 => ?_, fun m h7 h8 h9 =>
          h4 m h7 ⟨h9, h8⟩⟩)
        by_contra h9
        exact h5 ⟨l, h7, h8, gp_nonneg _ _ _, (not_le.1 h9).le⟩
    _ ≤ _ := (prob_or_le _ _).trans (by gcongr; exact (prob_or_le _ _).trans (by gcongr))

variable (v α) in
/-- The mean number of pairs at distance less than `1` whose adjacency at present differs from their
adjacency at displacement `b`. -/
def turnover (b : ℝ) : ℝ≥0∞ := mean fun i j t =>
  chi (gp v α i j t < 1) * chi (¬(Succ v α i j t ↔ Succ v α i j (jt v α b i j t)))

theorem turnover_add_le (hv : Function.Injective v) (hk : 2 ≤ k) {b κ : ℝ} (hκ : 0 ≤ κ) :
    turnover v α b + (∫⁻ x in Ico (0 : ℝ) k, dens v α x * chi (x < 1))
      ≤ dens v α b + 2 * (prob (NoJoin v α b) + prob (Skip v α b κ) + ENNReal.ofReal κ) := by
  have m0 : ∀ i j : Fin k, Measurable fun t => gp v α i j t < 1 := fun i j =>
    measurable_lt (measurable_gp i j) measurable_const
  have m1 : ∀ i j : Fin k, Measurable fun t => chi (gp v α i j t < 1) *
      chi (¬(Succ v α i j t ↔ Succ v α i j (jt v α b i j t))) := fun i j => by
    refine (measurable_chi' (m0 i j)).mul (measurable_chi' ?_)
    exact ((measurable_succ i j).iff (measurable_succ_jt b i j)).not
  have m2 : ∀ i j : Fin k, Measurable fun t => chi (Succ v α i j (jt v α b i j t)) *
      chi (gp v α i j t < 1) := fun i j =>
    (measurable_chi_jt b i j).mul (measurable_chi' (m0 i j))
  have m3 : ∀ i j : Fin k, Measurable fun t => gp v α i j t < 1 ∧ ¬Jn v α b i j t := fun i j =>
    (m0 i j).and (measurable_Jn b i j).not
  have m4 : Measurable fun x : ℝ => chi (x < 1) :=
    measurable_chi' (measurable_lt measurable_id measurable_const)
  have h1 : prob (fun j t => ∃ i, i ≠ j ∧ Succ v α i j t ∧ gp v α i j t < 1 ∧ ¬Jn v α b i j t)
      ≤ prob (NoJoin v α b) + prob (Skip v α b κ) + ENNReal.ofReal κ := by
    have h2 := (prob_prev_le (v := v) (α := α) fun i t =>
      ∃ l, l ≠ i ∧ Succ v α l i t ∧ gp v α l i t ∈ Icc 0 κ).trans (prob_gap_prev_le hv hκ)
    rw [sub_zero] at h2
    calc _ ≤ prob (fun j t => (NoJoin v α b j t ∨ Skip v α b κ j t) ∨ ∃ i, i ≠ j ∧
            Succ v α i j t ∧ ∃ l, l ≠ i ∧ Succ v α l i t ∧ gp v α l i t ∈ Icc 0 κ) := by
          refine prob_mono (.of_forall fun t j ⟨i, h1, h2, h3, h4⟩ => ?_)
          by_cases h5 : ∃ l, l ≠ i ∧ Succ v α l i t ∧ gp v α l i t ∈ Icc 0 κ
          · exact .inr ⟨i, h1, h2, h5⟩
          by_cases h6 : ∃ m, m ≠ j ∧ Jn v α b m j t
          · refine .inl (.inr ⟨i, h1, h2, h3, h4, h6, fun l h7 h8 => ?_⟩)
            by_contra h9
            exact h5 ⟨l, h7, h8, gp_nonneg _ _ _, (not_le.1 h9).le⟩
          · push Not at h6
            exact .inl (.inl ⟨i, h1, h2, h3, h6⟩)
      _ ≤ _ := (prob_or_le _ _).trans (by gcongr; exact prob_or_le _ _)
  have h2 : mean (fun i j t => chi (Succ v α i j (jt v α b i j t)) * chi (gp v α i j t < 1))
      = dens v α b := by
    rw [mean_join hv (by omega) b fun x => chi (x < 1), lintegral_chi_lt_one (by omega), mul_one]
  rw [← mean_succ hv (by omega) m4, turnover, ← mean_add m1]
  calc _ ≤ mean (fun i j t => chi (Succ v α i j (jt v α b i j t)) * chi (gp v α i j t < 1) +
          2 * (chi (Succ v α i j t) * chi (gp v α i j t < 1 ∧ ¬Jn v α b i j t))) := by
        refine mean_mono fun i j _ => .of_forall fun t => ?_
        simp only [Jn]
        by_cases a1 : gp v α i j t < 1 <;> by_cases a2 : Succ v α i j t <;>
          by_cases a3 : Succ v α i j (jt v α b i j t) <;> simp [chi, a1, a2, a3, one_add_one_eq_two]
    _ ≤ _ := by
        rw [mean_add m2, h2, mean_const_mul (by simp), mean_succ_front m3]
        gcongr

/-! ### The bound for the turnover -/

/-- The arithmetic of the comparison, with `h = κ²`. -/
theorem turnover_arith {g T Th p l U Y L c h κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hh : h = κ ^ 2)
    (hg : 0 ≤ g) (hL : 0 ≤ L)
    (h1 : g * ((1 + h) ^ 2 / 2) + 1 ≤ 1 + h + Th) (h2 : g * (1 / 2) + h * L + 1 ≤ 1 + T)
    (h3 : Th + h ≤ T + h * (p + h)) (h4 : p ≤ T + l) (h5 : l + κ * U ≤ g * (1 / 2) + Y)
    (h6 : Y ≤ L + h + h) (h8 : c + p ≤ g + 2 * (Y + U + κ)) :
    c ≤ 9 / κ ^ 3 * (T - g * (1 / 2)) + 13 * κ := by
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh1 : h ≤ κ := by rw [hh]; nlinarith
  obtain ⟨x, hx⟩ : ∃ x, T - g * (1 / 2) = h * x := ⟨(T - g * (1 / 2)) / h, by field_simp⟩
  have a2 : L ≤ x := by
    have : h * L ≤ h * x := by linarith
    exact le_of_mul_le_mul_left this hh0
  have hx0 : 0 ≤ x := hL.trans a2
  have a1 : g - p ≤ x + h := by
    have : h * (g - p) ≤ h * (x + h) := by nlinarith [mul_nonneg hg (sq_nonneg h)]
    exact le_of_mul_le_mul_left this hh0
  have a4 : h * x ≤ x := mul_le_of_le_one_left hx0 (hh1.trans hκ1)
  have a3 : U ≤ 3 * (x / κ) + 3 * κ := by
    have h7 : κ * U ≤ κ * (3 * (x / κ) + 3 * κ) := by
      have : κ * (3 * (x / κ) + 3 * κ) = 3 * x + 3 * h := by rw [hh]; field_simp
      rw [this]; linarith
    exact le_of_mul_le_mul_left h7 hκ
  have a5 : 9 / κ ^ 3 * (T - g * (1 / 2)) = 9 * (x / κ) := by rw [hx, hh]; field_simp
  have a6 : x ≤ x / κ := by rw [le_div_iff₀ hκ]; nlinarith
  rw [a5]; linarith

theorem lintegral_dens_mul_ne_top (hv : Function.Injective v) (hk : 2 ≤ k) {f : ℝ → ℝ≥0∞} (C : ℝ)
    (h : ∀ x ∈ Ico (0 : ℝ) k, f x ≤ ENNReal.ofReal C) :
    ∫⁻ x in Ico (0 : ℝ) k, dens v α x * f x ≠ ∞ := by
  refine ne_top_of_le_ne_top (ofReal_ne_top (r := C)) ?_
  calc _ ≤ ∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal C :=
        setLIntegral_mono' measurableSet_Ico fun x hx => mul_le_mul_right (h x hx) _
    _ = _ := by rw [lintegral_mul_const _ measurable_dens, lintegral_dens hv hk, one_mul]

/-- The first moment of the gaps above `1`. -/
theorem lintegral_dens_sub_ne_top (hv : Function.Injective v) (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal (x - c) ≠ ∞ :=
  lintegral_dens_mul_ne_top hv hk k fun x hx => ofReal_le_ofReal (by linarith [hx.2])

/-- **The turnover is small when the deficit is small.** -/
theorem turnover_le (hv : Function.Injective v) (hk : 2 ≤ k) {b κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hb : 1 + κ ^ 2 < b) (hbk : b < k) :
    turnover v α b + ENNReal.ofReal (9 / κ ^ 3) * (dens v α b * ENNReal.ofReal (1 / 2)) ≤
      ENNReal.ofReal (9 / κ ^ 3) *
        (∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal (x - 1)) +
      ENNReal.ofReal (13 * κ) := by
  obtain ⟨h, hh⟩ : ∃ h, h = κ ^ 2 := ⟨_, rfl⟩
  rw [← hh] at hb
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh1 : h ≤ 1 := by rw [hh]; nlinarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have md := measurable_dens (v := v) (α := α)
  have mlt : Measurable fun x : ℝ => chi (x < 1) :=
    measurable_chi' (measurable_lt measurable_id measurable_const)
  have h1 := window_ineq (α := α) hv hk (b := b) (c := 1 + h) (e := 0) (by linarith) hb hbk
    (by linarith)
  have h2 := window_ineq (α := α) hv hk (b := b) (c := 1) (e := h) one_pos (by linarith) hbk hh1
  have h5 := front_total (α := α) hv hk (b := b) hκ.le
  have h6 := prob_noJoin_le (α := α) hv (b := b) hh0.le
  have h8 := turnover_add_le (α := α) hv hk (b := b) hκ.le
  have hd1 := lintegral_dens (α := α) hv hk
  -- pointwise inequalities for the weights
  have h3 : (∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal (x - (1 + h))) + ENNReal.ofReal h
      ≤ (∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal (x - 1)) + ENNReal.ofReal h *
        ((∫⁻ x in Ico (0 : ℝ) k, dens v α x * chi (x < 1)) + ENNReal.ofReal h) := by
    have hw : ∫⁻ x in Ico (0 : ℝ) k, (Icc 1 (1 + h)).indicator 1 x ≤ ENNReal.ofReal h := by
      refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
      rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, add_sub_cancel_left]
    calc _ = ∫⁻ x in Ico (0 : ℝ) k,
          dens v α x * (ENNReal.ofReal (x - (1 + h)) + ENNReal.ofReal h) := by
          simp only [mul_add]
          rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ md, hd1, one_mul]
      _ ≤ ∫⁻ x in Ico (0 : ℝ) k, (dens v α x * ENNReal.ofReal (x - 1) +
            ENNReal.ofReal h * (dens v α x * chi (x < 1) + (Icc 1 (1 + h)).indicator 1 x)) := by
          refine lintegral_mono fun x => ?_
          have hd := dens_le_one (α := α) hv x
          rcases lt_or_ge x 1 with h7 | h7
          · rw [chi_true h7, mul_one, ofReal_of_nonpos (by linarith), zero_add]
            exact le_add_left ((mul_comm _ _).trans_le (mul_le_mul_right le_self_add _))
          rcases le_or_gt x (1 + h) with h9 | h9
          · rw [indicator_of_mem (⟨h7, h9⟩ : x ∈ Icc 1 (1 + h)),
              ofReal_of_nonpos (p := x - (1 + h)) (by linarith), zero_add]
            refine le_add_left ?_
            rw [mul_comm]
            exact mul_le_mul_right (hd.trans le_add_self) _
          · refine le_add_right ?_
            rw [← ofReal_add (by linarith) hh0.le]
            exact mul_le_mul_right (ofReal_le_ofReal (by linarith)) _
      _ = _ + ENNReal.ofReal h * ((∫⁻ x in Ico (0 : ℝ) k, dens v α x * chi (x < 1)) +
            ∫⁻ x in Ico (0 : ℝ) k, (Icc 1 (1 + h)).indicator 1 x) := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ofReal_ne_top,
            lintegral_add_left (by fun_prop)]
      _ ≤ _ := by gcongr
  have h4 : (∫⁻ x in Ico (0 : ℝ) k, dens v α x * chi (x < 1)) ≤
      (∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal (x - 1)) +
        ∫⁻ x in Ico (0 : ℝ) k, dens v α x * short x := by
    have hid := one_le_lintegral_dens (α := α) hv hk
    have h7 : (∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal (1 - x)) ≤
        ∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal (x - 1) := by
      refine (ENNReal.add_le_add_iff_left one_ne_top).1 ?_
      calc _ ≤ (∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal x) +
            ∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal (1 - x) := by gcongr
        _ = ∫⁻ x in Ico (0 : ℝ) k, (dens v α x + dens v α x * ENNReal.ofReal (x - 1)) := by
          rw [← lintegral_add_left (by fun_prop)]
          refine setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
          rw [← mul_add, ← mul_one_add]
          congr 1
          rcases le_total x 1 with h9 | h9
          · rw [ofReal_of_nonpos (p := x - 1) (by linarith), ← ofReal_add hx.1 (by linarith)]
            norm_num
          · rw [ofReal_of_nonpos (p := 1 - x) (by linarith), ← ofReal_one,
              ← ofReal_add zero_le_one (by linarith), add_sub_cancel, add_zero]
        _ = _ := by rw [lintegral_add_left md, hd1]
    refine le_trans ?_ (add_le_add_left h7 _)
    rw [← lintegral_add_left (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Ico fun x hx => ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    by_cases h9 : x < 1
    · rw [chi_true h9, short, chi_true h9, mul_one, ← ofReal_add (by linarith) hx.1]
      norm_num
    · rw [chi_false h9]; exact zero_le
  have ne1 := lintegral_dens_sub_ne_top (α := α) hv hk zero_le_one
  have ne2 := lintegral_dens_sub_ne_top (α := α) hv hk (c := 1 + h) (by linarith)
  have ne3 : ∫⁻ x in Ico (0 : ℝ) k, dens v α x * short x ≠ ∞ :=
    lintegral_dens_mul_ne_top hv hk k fun x hx => by
      calc short x ≤ ENNReal.ofReal x * 1 := mul_le_mul_right (chi_le_one _) _
        _ ≤ _ := by rw [mul_one]; exact ofReal_le_ofReal hx.2.le
  have ne4 : ∫⁻ x in Ico (0 : ℝ) k, dens v α x * chi (x < 1) ≠ ∞ :=
    lintegral_dens_mul_ne_top hv hk 1 fun x hx => by rw [ofReal_one]; exact chi_le_one _
  have ne5 : dens v α b ≠ ∞ := ne_top_of_le_ne_top one_ne_top (dens_le_one hv b)
  have ne6 := prob_ne_top (Skip v α b κ)
  have ne7 := prob_ne_top (NoJoin v α b)
  have ne8 := prob_ne_top (Loose v α 1 h b)
  have ne9 : turnover v α b ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (le_self_add.trans h8)
    finiteness
  rw [ofReal_zero, zero_mul, add_zero] at h1
  rw [one_pow] at h2
  generalize (∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal (x - 1)) = T at *
  generalize (∫⁻ x in Ico (0 : ℝ) k, dens v α x * ENNReal.ofReal (x - (1 + h))) = Th at *
  generalize (∫⁻ x in Ico (0 : ℝ) k, dens v α x * short x) = l at *
  generalize (∫⁻ x in Ico (0 : ℝ) k, dens v α x * chi (x < 1)) = p at *
  generalize dens v α b = g at *
  generalize prob (Skip v α b κ) = U at *
  generalize prob (NoJoin v α b) = Y at *
  generalize prob (Loose v α 1 h b) = L at *
  generalize turnover v α b = c at *
  lift T to NNReal using ne1
  lift Th to NNReal using ne2
  lift l to NNReal using ne3
  lift p to NNReal using ne4
  lift g to NNReal using ne5
  lift U to NNReal using ne6
  lift Y to NNReal using ne7
  lift L to NNReal using ne8
  lift c to NNReal using ne9
  lift κ to NNReal using hκ.le
  lift h to NNReal using hh0.le
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [e2] at h8
  simp (disch := positivity) only [← ENNReal.ofReal_coe_nnreal, ← ofReal_one, ← ofReal_mul,
    ← ofReal_add, ofReal_le_ofReal_iff] at h1 h2 h3 h4 h5 h6 h8 ⊢
  have key := turnover_arith (g := g) (T := T) (Th := Th) (p := p) (l := l) (U := U) (Y := Y)
    (L := L) (c := c) (h := h) (κ := κ) hκ hκ1 hh g.2 L.2 h1 h2 h3 h4 h5 h6 h8
  linarith

end Paper2
