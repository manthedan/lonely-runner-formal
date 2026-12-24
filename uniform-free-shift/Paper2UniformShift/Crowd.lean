module

public import Paper2UniformShift.Local
import Mathlib.Tactic

/-! # A second moment argument

The numbers of runners with labels in given sets in two adjacent windows. Two runners are independent,
so the variance is at most the mean; hence for most runners of a set `S` there is a runner of a set `H`
behind it at a distance of order `k / |H|`. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

variable {k : ℕ} {v : Fin k → ℤ} {α : Fin k → ℝ}

/-- Whether runner `i` is at a backward distance in `[a, b)` from the point `q.2` at time `q.1`. -/
def inW (v : Fin k → ℤ) (α : Fin k → ℝ) (a b : ℝ) (i : Fin k) (q : ℝ × ℝ) : ℝ≥0∞ :=
  chi (a ≤ back v α q.2 i q.1 ∧ back v α q.2 i q.1 < b)

@[fun_prop]
theorem measurable_inW (a b : ℝ) (i : Fin k) : Measurable (inW v α a b i) := by
  have h : Measurable fun q : ℝ × ℝ => back v α q.2 i q.1 := by unfold back pos; fun_prop
  exact measurable_chi ((measurableSet_le measurable_const h).inter
    (measurableSet_lt h measurable_const))

theorem lintegral_arc' {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (c : ℝ) :
    ∫⁻ z in I01, chi (a ≤ Int.fract (z - c) ∧ Int.fract (z - c) < b) = ENNReal.ofReal (b - a) := by
  rw [← lintegral_arc ha hb c]
  refine lintegral_congr fun z => ?_
  unfold chi
  congr

theorem lintegral_inW {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (i : Fin k) (t : ℝ) :
    ∫⁻ z in I01, inW v α a b i (t, z) = ENNReal.ofReal (b - a) :=
  lintegral_arc' ha hb (pos v α i t)

theorem inW_mul_self (a b : ℝ) (i : Fin k) (q : ℝ × ℝ) :
    inW v α a b i q * inW v α a b i q = inW v α a b i q := by
  unfold inW; rw [← chi_and, and_self]

/-- **Two runners are independent.** -/
theorem lintegral_inW_mul (hv : Function.Injective v) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {i j : Fin k} (hij : i ≠ j) :
    ∫⁻ q, inW v α a b i q * inW v α a b j q ∂vol01.prod vol01
      = ENNReal.ofReal (b - a) * ENNReal.ofReal (b - a) := by
  set W : ℝ → ℝ≥0∞ := fun x => chi (a ≤ Int.fract x ∧ Int.fract x < b) with hW
  have mW : Measurable W := measurable_chi ((measurableSet_le measurable_const measurable_fract).inter
    (measurableSet_lt measurable_fract measurable_const))
  have hper : Function.Periodic W 1 := fun x => by simp only [hW, Int.fract_add_one]
  have hW0 : ∀ c, ∫⁻ x in I01, W (x - c) = ENNReal.ofReal (b - a) := fun c => lintegral_arc' ha hb c
  have h1 : ∀ t, ∫⁻ z in I01, inW v α a b i (t, z) * inW v α a b j (t, z)
      = ∫⁻ z in I01, W z * W (z - (pos v α j t - pos v α i t)) := by
    intro t
    rw [← lintegral_period_sub (g := fun z => W z * W (z - (pos v α j t - pos v α i t)))
      (fun x => by
        simp only [hper x]; rw [show x + 1 - (pos v α j t - pos v α i t)
          = x - (pos v α j t - pos v α i t) + 1 by ring, hper]) (pos v α i t)]
    refine lintegral_congr fun z => ?_
    simp only [inW, hW, back]
    rw [show z - pos v α i t - (pos v α j t - pos v α i t) = z - pos v α j t by ring]
  have h2 : ∀ z, ∫⁻ t in I01, W (z - (pos v α j t - pos v α i t)) = ENNReal.ofReal (b - a) := by
    intro z
    have h3 := lintegral_disp (α := Function.update α i (α i + z)) hv hij.symm (Φ := W)
    have h4 : ∀ t, W (disp v (Function.update α i (α i + z)) j i t)
        = W (z - (pos v α j t - pos v α i t)) := by
      intro t
      simp only [hW, disp, pos, Function.update_self, Function.update_of_ne hij.symm, Int.fract_fract]
      rw [show α i + z + v i * t - (α j + v j * t) = z - (α j + v j * t - (α i + v i * t)) by ring]
    simp only [h4] at h3
    rw [h3, ← hW0 0]
    simp only [sub_zero]
  have mF : Measurable fun q : ℝ × ℝ => W q.2 * W (q.2 - (pos v α j q.1 - pos v α i q.1)) := by
    unfold pos; fun_prop
  rw [lintegral_prod _ (by fun_prop)]
  simp only [h1]
  rw [lintegral_lintegral_swap mF.aemeasurable]
  have h3 : ∀ z, ∫⁻ t in I01, W z * W (z - (pos v α j t - pos v α i t))
      = W z * ENNReal.ofReal (b - a) := fun z => by
    rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top one_ne_top (chi_le_one _)), h2]
  simp only [h3]
  rw [lintegral_mul_const _ mW]
  congr 1
  simpa only [sub_zero] using hW0 0

/-- The number of runners with label in `S` in a window. -/
def cnt (v : Fin k → ℤ) (α : Fin k → ℝ) (a b : ℝ) (S : Finset (Fin k)) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ∑ i ∈ S, inW v α a b i q

@[fun_prop]
theorem measurable_cnt (a b : ℝ) (S : Finset (Fin k)) : Measurable (cnt v α a b S) := by
  unfold cnt; fun_prop

theorem cnt_ne_top (a b : ℝ) (S : Finset (Fin k)) (q : ℝ × ℝ) : cnt v α a b S q ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun _ _ => ne_top_of_le_ne_top one_ne_top (chi_le_one _)

theorem lintegral_cnt {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (S : Finset (Fin k)) :
    ∫⁻ q, cnt v α a b S q ∂vol01.prod vol01 = ENNReal.ofReal (S.card * (b - a)) := by
  unfold cnt
  rw [lintegral_finsetSum _ fun i _ => measurable_inW a b i]
  have h : ∀ i, ∫⁻ q, inW v α a b i q ∂vol01.prod vol01 = ENNReal.ofReal (b - a) := fun i => by
    rw [lintegral_prod _ (by fun_prop)]
    simp only [lintegral_inW ha hb]
    simp
  simp only [h]
  rw [Finset.sum_const, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul (by positivity)]

/-- **The second moment.** -/
theorem lintegral_cnt_sq (hv : Function.Injective v) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (S : Finset (Fin k)) : ∫⁻ q, cnt v α a b S q ^ 2 ∂vol01.prod vol01
      ≤ ENNReal.ofReal (S.card * (b - a) + (S.card * (b - a)) ^ 2) := by
  have hab' : 0 ≤ b - a := by linarith
  have h1 : ∀ i j, ∫⁻ q, inW v α a b i q * inW v α a b j q ∂vol01.prod vol01
      ≤ (if i = j then ENNReal.ofReal (b - a) else 0) + ENNReal.ofReal ((b - a) ^ 2) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      simp only [inW_mul_self]
      rw [lintegral_prod _ (by fun_prop)]
      simp only [lintegral_inW ha hb]
      simp
    · rw [ite_eq_right hij, zero_add, lintegral_inW_mul hv ha hb hij, ← ofReal_mul hab', sq]
  simp only [cnt, sq, Finset.sum_mul_sum]
  rw [lintegral_finsetSum _ fun i _ => by fun_prop]
  calc _ ≤ ∑ i ∈ S, ∑ j ∈ S, ((if i = j then ENNReal.ofReal (b - a) else 0) +
        ENNReal.ofReal ((b - a) ^ 2)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [lintegral_finsetSum _ fun j _ => by fun_prop]
        exact Finset.sum_le_sum fun j _ => h1 i j
    _ = S.card * ENNReal.ofReal (b - a) + S.card * (S.card * ENNReal.ofReal ((b - a) ^ 2)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
        congr 1
        rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
        rw [← ofReal_natCast, ← ofReal_mul (by positivity), ← ofReal_mul (by positivity),
          ← ofReal_mul (by positivity), ← ofReal_add (by positivity) (by positivity)]
        congr 1; ring

theorem sq_mul_chi_le (n : ℝ≥0∞) (hn : n ≠ ∞) (μ : NNReal) :
    (μ : ℝ≥0∞) ^ 2 * chi (n = 0) + 2 * μ * n ≤ n ^ 2 + (μ : ℝ≥0∞) ^ 2 := by
  by_cases h : n = 0
  · rw [chi_true h, h]; simp
  · rw [chi_false h, mul_zero, zero_add]
    lift n to NNReal using hn
    norm_cast
    rw [← NNReal.coe_le_coe]; push_cast
    nlinarith [sq_nonneg ((μ : ℝ) - n)]

theorem mul_chi_le (n : ℝ≥0∞) (hn : n ≠ ∞) (P : Prop) {θ : ℝ} (hθ : 0 < θ) :
    n * chi P ≤ ENNReal.ofReal (θ / 2) * n ^ 2 + ENNReal.ofReal (1 / (2 * θ)) * chi P := by
  by_cases h : P
  · rw [chi_true h, mul_one, mul_one]
    lift n to NNReal using hn
    rw [← ENNReal.ofReal_coe_nnreal, ← ofReal_pow n.coe_nonneg, ← ofReal_mul (by positivity),
      ← ofReal_add (by positivity) (by positivity)]
    refine ofReal_le_ofReal ?_
    have h1 : 0 ≤ (θ * n - 1) ^ 2 / (2 * θ) := by positivity
    have h2 : (θ * n - 1) ^ 2 / (2 * θ) = θ / 2 * n ^ 2 + 1 / (2 * θ) - n := by field_simp; ring
    linarith
  · rw [chi_false h, mul_zero]; exact zero_le

/-- **Runners of `H` are close behind most runners of `S`.** -/
theorem prob_far_le (hv : Function.Injective v) {S H : Finset (Fin k)} (hHS : H.card ≤ S.card)
    (hH : 0 < H.card) : prob (fun i t => i ∈ S ∧ ∀ h ∈ H, 45000 * k / H.card < gp v α h i t)
      ≤ ENNReal.ofReal (S.card / k / 100) := by
  have hH' : (0 : ℝ) < H.card := by exact_mod_cast hH
  have hS' : (H.card : ℝ) ≤ S.card := by exact_mod_cast hHS
  have hS0 : (0 : ℝ) < S.card := hH'.trans_le hS'
  obtain ⟨h0, hh0⟩ := Finset.card_pos.1 hH
  have hk : (0 : ℝ) < k := card_pos_of h0
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 22500 / H.card := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hL : 45000 * k / H.card = k * (2 * l) := by rw [hl]; ring
  rw [hL]
  rcases le_or_gt 1 (2 * l) with h2l | h2l
  · refine le_trans (le_of_eq ?_) zero_le
    unfold prob
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    refine measure_mono_null (t := ∅) (fun t ht => ?_) measure_empty
    have h1 := ht.2 h0 hh0
    have h2 := gp_lt (v := v) (α := α) h0 i t
    nlinarith
  -- the events
  set B : ℝ × ℝ → ℝ≥0∞ := cnt v α l (2 * l) H with hB
  set A : ℝ × ℝ → ℝ≥0∞ := cnt v α 0 l S with hA
  have mB : Measurable B := measurable_cnt _ _ _
  have mA : Measurable A := measurable_cnt _ _ _
  have mB0 : Measurable fun q => chi (B q = 0) := measurable_chi (mB (measurableSet_singleton 0))
  have mE : ∀ i, Measurable fun t => ∀ h ∈ H, k * (2 * l) < gp v α h i t := fun i =>
    Measurable.forall fun h => measurable_const.imp (measurable_lt measurable_const (measurable_gp h i))
  -- the probability of an empty window
  have hP0 : ∫⁻ q, chi (B q = 0) ∂vol01.prod vol01 ≤ ENNReal.ofReal (1 / 22500) := by
    have h1 : ∫⁻ q, ((22500 : NNReal) : ℝ≥0∞) ^ 2 * chi (B q = 0) + 2 * (22500 : NNReal) * B q
        ∂vol01.prod vol01 ≤ ∫⁻ q, B q ^ 2 + ((22500 : NNReal) : ℝ≥0∞) ^ 2 ∂vol01.prod vol01 :=
      lintegral_mono fun q => sq_mul_chi_le _ (cnt_ne_top _ _ _ _) _
    have e1 : (H.card : ℝ) * (2 * l - l) = 22500 := by rw [hl]; field_simp; ring
    have h2 := lintegral_cnt (v := v) (α := α) hl0.le h2l.le H
    have h3 := lintegral_cnt_sq (α := α) hv hl0.le h2l.le (by linarith) H
    rw [← hB, e1] at h2 h3
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ mB0, lintegral_const_mul _ mB, h2,
      lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one] at h1
    have h4 := h1.trans (add_le_add_left h3 _)
    set P0 := ∫⁻ q, chi (B q = 0) ∂vol01.prod vol01 with hP
    have hP0t : P0 ≠ ∞ := by
      refine ne_top_of_le_ne_top one_ne_top ((lintegral_mono fun q => chi_le_one _).trans ?_)
      simp
    clear_value P0
    lift P0 to NNReal using hP0t
    have e2 : ((22500 : NNReal) : ℝ≥0∞) = ENNReal.ofReal 22500 := by simp
    have e3 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [e2, e3] at h4
    simp (disch := positivity) only [← ENNReal.ofReal_coe_nnreal, ← ofReal_mul,
      ← ofReal_add, ← ofReal_pow, ofReal_le_ofReal_iff] at h4 ⊢
    linarith
  -- a runner of `S` without a runner of `H` behind it is only in windows of the kind above
  have key : ENNReal.ofReal l * ∑ i ∈ S, vol01 {t | ∀ h ∈ H, k * (2 * l) < gp v α h i t}
      ≤ ∫⁻ q, A q * chi (B q = 0) ∂vol01.prod vol01 := by
    have h1 : ∀ i t, ENNReal.ofReal l * chi (∀ h ∈ H, k * (2 * l) < gp v α h i t)
        ≤ ∫⁻ z in I01, inW v α 0 l i (t, z) * chi (B (t, z) = 0) := by
      intro i t
      by_cases hE : ∀ h ∈ H, k * (2 * l) < gp v α h i t
      swap
      · rw [chi_false hE, mul_zero]; exact zero_le
      rw [chi_true hE, mul_one]
      calc ENNReal.ofReal l = ∫⁻ z in I01, inW v α 0 l i (t, z) := by
            rw [lintegral_inW le_rfl (by linarith), sub_zero]
        _ ≤ _ := lintegral_mono fun z => ?_
      by_cases hz : 0 ≤ back v α z i t ∧ back v α z i t < l
      swap
      · simp only [inW]; rw [chi_false hz]; exact zero_le
      rw [chi_true, mul_one]
      refine Finset.sum_eq_zero fun h hh => chi_false fun h2 => ?_
      have h3 := hE h hh
      have h4 : back v α z i t ≤ back v α z h t := by linarith [h2.1]
      have h5 : gp v α h i t = k * (back v α z h t - back v α z i t) := by
        rw [gp, disp_eq_back_sub h4]
      rw [h5] at h3
      have h6 := lt_of_mul_lt_mul_left h3 hk.le
      linarith [h2.2, hz.1]
    have mI : ∀ i, Measurable fun q => inW v α 0 l i q * chi (B q = 0) := fun i =>
      (measurable_inW 0 l i).mul mB0
    calc _ = ∑ i ∈ S, ∫⁻ t in I01, ENNReal.ofReal l *
          chi (∀ h ∈ H, k * (2 * l) < gp v α h i t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_chi (mE i)]
      _ ≤ ∑ i ∈ S, ∫⁻ q, inW v α 0 l i q * chi (B q = 0) ∂vol01.prod vol01 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [lintegral_prod _ (mI i).aemeasurable]
          exact lintegral_mono fun t => h1 i t
      _ = _ := by
          rw [← lintegral_finsetSum _ fun i _ => mI i]
          simp only [hA, cnt, Finset.sum_mul]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = S.card * l := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    have : 1 * 22500 ≤ (S.card / H.card : ℝ) * 22500 := by
      gcongr; rw [one_le_div hH']; exact hS'
    rw [hm, hl]; linarith [this, show (S.card : ℝ) * (22500 / H.card) = S.card / H.card * 22500 by ring]
  have hθ : 0 < 1 / (150 * m) := by positivity
  have hsum : ENNReal.ofReal l * ∑ i ∈ S, vol01 {t | ∀ h ∈ H, k * (2 * l) < gp v α h i t}
      ≤ ENNReal.ofReal l * ENNReal.ofReal (S.card / 100) := by
    refine key.trans ?_
    calc _ ≤ ∫⁻ q, ENNReal.ofReal (1 / (150 * m) / 2) * A q ^ 2 +
          ENNReal.ofReal (1 / (2 * (1 / (150 * m)))) * chi (B q = 0) ∂vol01.prod vol01 :=
          lintegral_mono fun q => mul_chi_le _ (cnt_ne_top _ _ _ _) _ hθ
      _ = ENNReal.ofReal (1 / (150 * m) / 2) * (∫⁻ q, A q ^ 2 ∂vol01.prod vol01) +
          ENNReal.ofReal (1 / (2 * (1 / (150 * m)))) *
            ∫⁻ q, chi (B q = 0) ∂vol01.prod vol01 := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
            lintegral_const_mul _ mB0]
      _ ≤ ENNReal.ofReal (1 / (150 * m) / 2) * ENNReal.ofReal (m + m ^ 2) +
          ENNReal.ofReal (1 / (2 * (1 / (150 * m)))) * ENNReal.ofReal (1 / 22500) := by
          have h2 := lintegral_cnt_sq (α := α) hv le_rfl (by linarith : l ≤ 1) hl0.le S
          rw [sub_zero, ← hm, ← hA] at h2
          gcongr
      _ ≤ _ := by
          rw [← ofReal_mul (by positivity), ← ofReal_mul (by positivity), ← ofReal_mul hl0.le,
            ← ofReal_add (by positivity) (by positivity)]
          refine ofReal_le_ofReal ?_
          have e1 : 1 / (150 * m) / 2 * (m + m ^ 2) = (1 + m) / 300 := by field_simp; ring
          have e2 : 1 / (2 * (1 / (150 * m))) * (1 / 22500) = m / 300 := by field_simp; ring
          have e3 : l * (S.card / 100) = m / 100 := by rw [hm]; ring
          rw [e1, e2, e3]; linarith
  have hsum' : ∑ i ∈ S, vol01 {t | ∀ h ∈ H, k * (2 * l) < gp v α h i t}
      ≤ ENNReal.ofReal (S.card / 100) :=
    (ENNReal.mul_le_mul_iff_right (ofReal_pos.2 hl0).ne' ofReal_ne_top).1 hsum
  calc _ = ENNReal.ofReal (1 / k) *
        ∑ i ∈ S, vol01 {t | ∀ h ∈ H, k * (2 * l) < gp v α h i t} := by
        unfold prob
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hi]]
        exact Finset.sum_congr rfl fun i hi => by simp only [hi, true_and]
    _ ≤ ENNReal.ofReal (1 / k) * ENNReal.ofReal (S.card / 100) := mul_le_mul_right hsum' _
    _ = _ := by rw [← ofReal_mul (by positivity)]; congr 1; ring

end Paper2
