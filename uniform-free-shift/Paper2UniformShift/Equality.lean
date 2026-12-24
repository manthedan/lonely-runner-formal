module

public import Paper2UniformShift.Integrals
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic

/-! # The averaged window inequality and its equality case

Suppose that the arcs of radius `ℓ = 1/k` around the runners cover the circle at every time. After
averaging over the length `b ∈ (ℓ, 2ℓ)` with the weight `b - ℓ`, the mean number of joins is at least
the mean of `(n - 1)₊`. Hence the window inequality is an equality almost everywhere. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

variable {ι : Type*} [Fintype ι] {v : ι → ℤ} {α : ι → ℝ} {ℓ : ℝ}

/-- The weight `(b - ℓ)₊` on the range `ℓ < b ≤ 2ℓ` of the lengths `b`. -/
def wt (ℓ b : ℝ) : ℝ≥0∞ := (Ioc ℓ (2 * ℓ)).indicator (fun b => ENNReal.ofReal (b - ℓ)) b

theorem measurable_wt : Measurable (wt ℓ) :=
  Measurable.indicator (f := fun b => ENNReal.ofReal (b - ℓ)) (by fun_prop) measurableSet_Ioc

theorem ofReal_le_wt {x : ℝ} (hx : x ≤ 2 * ℓ) : ENNReal.ofReal (x - ℓ) ≤ wt ℓ x := by
  unfold wt
  by_cases h : ℓ < x
  · rw [indicator_of_mem (show x ∈ Ioc ℓ (2 * ℓ) from ⟨h, hx⟩)]
  · rw [ofReal_of_nonpos (by linarith)]; exact zero_le

/-- The two weights have the same mass, by the reflection `x = 2ℓ - b`. -/
theorem lintegral_wt (hℓ : 0 < ℓ) (hℓ2 : 2 * ℓ < 1) :
    ∫⁻ b in I01, wt ℓ b = ∫⁻ x in I01, ENNReal.ofReal (ℓ - x) := by
  have h1 : ∫⁻ b in I01, wt ℓ b = ∫⁻ b in Ioc ℓ (2 * ℓ), ENNReal.ofReal (b - ℓ) := by
    unfold wt
    rw [setLIntegral_indicator measurableSet_Ioc, inter_eq_left.2]
    exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 : ∫⁻ x in I01, ENNReal.ofReal (ℓ - x) = ∫⁻ x in Ico 0 ℓ, ENNReal.ofReal (ℓ - x) := by
    rw [show I01 = Ico 0 ℓ ∪ Ico ℓ 1 from (Ico_union_Ico_eq_Ico hℓ.le (by linarith)).symm,
      lintegral_union measurableSet_Ico Ico_disjoint_Ico_same]
    have : ∫⁻ x in Ico ℓ 1, ENNReal.ofReal (ℓ - x) = ∫⁻ x in Ico ℓ 1, 0 :=
      setLIntegral_congr_fun measurableSet_Ico fun x hx => ofReal_of_nonpos (by linarith [hx.1])
    rw [this, lintegral_zero, add_zero]
  have h3 := (Measure.measurePreserving_sub_left volume (2 * ℓ)).setLIntegral_comp_emb
    (MeasurableEquiv.subLeft (2 * ℓ)).measurableEmbedding
    (fun x => ENNReal.ofReal (ℓ - x)) (Ioc ℓ (2 * ℓ))
  have h4 : (fun x => 2 * ℓ - x) '' Ioc ℓ (2 * ℓ) = Ico 0 ℓ := by
    rw [image_const_sub_Ioc]; congr 1 <;> ring
  rw [h1, h2]
  change ∫⁻ x in Ioc ℓ (2 * ℓ), ENNReal.ofReal (ℓ - (2 * ℓ - x)) = _ at h3
  rw [← h4, h3.symm]
  exact lintegral_congr fun x => by congr 1; ring

/-- Averaging the joins over `b`: the present displacement and the length `b` trade places. -/
theorem lintegral_join_pair (hv : Function.Injective v) (i j : ι) :
    ∫⁻ b in I01, wt ℓ b * ∫⁻ t in I01,
        chi (Join v α ℓ b i j t) * ENNReal.ofReal (ℓ - disp v α i j t)
      = (∫⁻ x in I01, ENNReal.ofReal (ℓ - x)) *
        ∫⁻ t in I01, chi (i ≠ j ∧ Succ v α i j t) * wt ℓ (disp v α i j t) := by
  by_cases hij : i = j
  · have h1 : ∀ b t, ¬Join v α ℓ b i j t := fun b t h => h.1 hij
    have h2 : ∀ t, ¬(i ≠ j ∧ Succ v α i j t) := fun t h => h.1 hij
    simp only [chi_false (h1 _ _), chi_false (h2 _), zero_mul, lintegral_zero, mul_zero]
  have hd : v j - v i ≠ 0 := sub_ne_zero.2 fun h => hij (hv h).symm
  have h := transfer hd (α j - α i) (φ := fun x => ENNReal.ofReal (ℓ - x)) (ψ := wt ℓ)
    (χ := fun t => chi (Succ v α i j t)) (by fun_prop) measurable_wt
    (measurable_chi (measurableSet_succ i j)) (fun t => by simp only [succ_add_one])
  simp only [← disp_eq] at h
  have e1 : ∀ b t, chi (Join v α ℓ b i j t) * ENNReal.ofReal (ℓ - disp v α i j t)
      = ENNReal.ofReal (ℓ - disp v α i j t) *
        chi (Succ v α i j (t + (b - disp v α i j t) / ((v j - v i : ℤ) : ℝ))) := by
    intro b t
    by_cases hlt : disp v α i j t < ℓ
    · rw [mul_comm]; congr 2
      simp [Join, hij, hlt, joinTime]
    · rw [ofReal_of_nonpos (by linarith)]; simp
  have e2 : ∀ t, chi (i ≠ j ∧ Succ v α i j t) * wt ℓ (disp v α i j t)
      = wt ℓ (disp v α i j t) * chi (Succ v α i j t) := by
    intro t; rw [mul_comm]; simp [hij]
  simp only [e1, e2]
  exact h

section measurability
variable {β : Type*} [MeasurableSpace β] {b t z : β → ℝ}

theorem measurable_chi_join (hb : Measurable b) (ht : Measurable t) (i j : ι) :
    Measurable fun x => chi (Join v α ℓ (b x) i j (t x)) := by
  have hd : Measurable fun x => disp v α i j (t x) := (measurable_disp i j).comp ht
  have h1 : Measurable fun x => joinTime v α (b x) i j (t x) := by unfold joinTime; fun_prop
  exact measurable_chi ((MeasurableSet.const _).inter ((measurableSet_lt hd
    measurable_const).inter (h1 (measurableSet_succ i j))))

theorem measurable_joins (hb : Measurable b) (ht : Measurable t) (hz : Measurable z) :
    Measurable fun x => ((joins v α ℓ (b x) (z x) (t x)).card : ℝ≥0∞) := by
  simp only [joins_card]
  refine Finset.measurable_fun_sum _ fun e _ => (measurable_chi_join hb ht e.1 e.2).mul
    (measurable_chi (measurableSet_lt (Measurable.add ?_ ((measurable_disp _ _).comp ht))
      measurable_const))
  exact (measurable_back e.2).comp (ht.prodMk hz)

theorem measurable_win (ht : Measurable t) (hz : Measurable z) :
    Measurable fun x => (((win v α ℓ (z x) (t x)).card - 1 : ℕ) : ℝ≥0∞) := by
  have h : Measurable fun x => (win v α ℓ (z x) (t x)).card := by
    classical
    simp only [win, Finset.card_filter]
    exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite
      (measurableSet_lt ((measurable_back i).comp (ht.prodMk hz)) measurable_const)
      measurable_const measurable_const
  exact (measurable_from_top (f := fun n : ℕ => ((n - 1 : ℕ) : ℝ≥0∞))).comp h

end measurability

/-- Lebesgue measure on one period. -/
abbrev vol01 : Measure ℝ := volume.restrict I01

instance : IsProbabilityMeasure vol01 := ⟨by simp⟩

/-- The mean number of joins, averaged over the length, the time and the window. -/
theorem lintegral_joins_total (hv : Function.Injective v) (hℓ1 : ℓ ≤ 1) :
    ∫⁻ p, wt ℓ p.1 * ((joins v α ℓ p.1 p.2.2 p.2.1).card : ℝ≥0∞) ∂vol01.prod (vol01.prod vol01)
      = (∫⁻ x in I01, ENNReal.ofReal (ℓ - x)) * ∑ e : ι × ι,
        ∫⁻ t in I01, chi (e.1 ≠ e.2 ∧ Succ v α e.1 e.2 t) * wt ℓ (disp v α e.1 e.2 t) := by
  have hm0 : ∀ e : ι × ι, Measurable fun p : ℝ × ℝ =>
      chi (Join v α ℓ p.1 e.1 e.2 p.2) * ENNReal.ofReal (ℓ - disp v α e.1 e.2 p.2) := by
    intro e
    have h0 : Measurable fun p : ℝ × ℝ => disp v α e.1 e.2 p.2 :=
      (measurable_disp _ _).comp measurable_snd
    exact (measurable_chi_join measurable_fst measurable_snd _ _).mul (by fun_prop)
  have hm : ∀ b, ∀ e : ι × ι, Measurable fun t =>
      chi (Join v α ℓ b e.1 e.2 t) * ENNReal.ofReal (ℓ - disp v α e.1 e.2 t) :=
    fun b e => (hm0 e).comp measurable_prodMk_left
  have hm2 : ∀ e : ι × ι, Measurable fun b => ∫⁻ t in I01,
      chi (Join v α ℓ b e.1 e.2 t) * ENNReal.ofReal (ℓ - disp v α e.1 e.2 t) :=
    fun e => (hm0 e).lintegral_prod_right'
  have h1 : ∀ b, ∫⁻ q : ℝ × ℝ, wt ℓ b * ((joins v α ℓ b q.2 q.1).card : ℝ≥0∞) ∂vol01.prod vol01
      = ∑ e : ι × ι, wt ℓ b * ∫⁻ t in I01,
        chi (Join v α ℓ b e.1 e.2 t) * ENNReal.ofReal (ℓ - disp v α e.1 e.2 t) := by
    intro b
    have hJ : Measurable fun q : ℝ × ℝ => ((joins v α ℓ b q.2 q.1).card : ℝ≥0∞) :=
      measurable_joins measurable_const measurable_fst measurable_snd
    rw [lintegral_const_mul _ hJ, lintegral_prod _ hJ.aemeasurable, ← Finset.mul_sum,
      ← lintegral_finsetSum _ fun e _ => hm b e]
    congr 1
    exact lintegral_congr fun t => lintegral_joins hℓ1 b t
  have hf : Measurable fun p : ℝ × ℝ × ℝ =>
      wt ℓ p.1 * ((joins v α ℓ p.1 p.2.2 p.2.1).card : ℝ≥0∞) :=
    (measurable_wt.comp measurable_fst).mul (measurable_joins measurable_fst
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
  rw [lintegral_prod _ hf.aemeasurable]
  simp only [h1]
  rw [lintegral_finsetSum _ (fun e _ => by have := hm2 e; have := measurable_wt (ℓ := ℓ); fun_prop),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => lintegral_join_pair hv e.1 e.2

/-- The mean of `(n - 1)₊`, averaged over the length, the time and the window. -/
theorem lintegral_win_total (hℓ : Fintype.card ι * ℓ = 1) (hℓ0 : 0 < ℓ) (hℓ2 : 2 * ℓ < 1) :
    ∫⁻ p, wt ℓ p.1 * (((win v α ℓ p.2.2 p.2.1).card - 1 : ℕ) : ℝ≥0∞) ∂vol01.prod (vol01.prod vol01)
      = (∫⁻ x in I01, ENNReal.ofReal (ℓ - x)) *
        ∫⁻ t in I01, ∫⁻ z in I01, chi (win v α ℓ z t = ∅) := by
  have hW : Measurable fun q : ℝ × ℝ => (((win v α ℓ q.2 q.1).card - 1 : ℕ) : ℝ≥0∞) :=
    measurable_win measurable_fst measurable_snd
  have h1 := lintegral_prod_mul (μ := vol01) (ν := vol01.prod vol01) (f := wt ℓ)
    (g := fun q : ℝ × ℝ => (((win v α ℓ q.2 q.1).card - 1 : ℕ) : ℝ≥0∞))
    measurable_wt.aemeasurable hW.aemeasurable
  refine h1.trans ?_
  rw [lintegral_wt hℓ0 hℓ2, lintegral_prod _ hW.aemeasurable]
  congr 1
  exact lintegral_congr fun t => lintegral_win hℓ (by linarith) t

theorem lintegral_wt_ne_top : ∫⁻ x in I01, ENNReal.ofReal (ℓ - x) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ofReal_ne_top (r := ℓ)) ?_
  calc ∫⁻ x in I01, ENNReal.ofReal (ℓ - x) ≤ ∫⁻ _ in I01, ENNReal.ofReal ℓ :=
        setLIntegral_mono measurable_const fun x hx => ofReal_le_ofReal (by linarith [hx.1])
    _ = ENNReal.ofReal ℓ := by simp

/-- **Rigidity of the baseline.** If the runners cover the circle at radius `1 / k` at every time,
then for almost every length `b ∈ (ℓ, 2ℓ)` and almost every time almost every window contains the
maximal number of joins. -/
theorem ae_joins_eq (hv : Function.Injective v) (hℓ : Fintype.card ι * ℓ = 1) (hℓ0 : 0 < ℓ)
    (hℓ2 : 2 * ℓ < 1) (H : Covered v α ℓ) :
    ∀ᵐ b : ℝ, b ∈ Ioc ℓ (2 * ℓ) → ∀ᵐ t ∂volume.restrict I01, ∀ᵐ z ∂volume.restrict I01,
      (joins v α ℓ b z t).card = (win v α ℓ z t).card - 1 := by
  have hcard : 2 ≤ Fintype.card ι := by
    by_contra h
    have h1 : (Fintype.card ι : ℝ) ≤ 1 := by exact_mod_cast (by omega : Fintype.card ι ≤ 1)
    nlinarith
  set M := vol01.prod (vol01.prod vol01)
  set f : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p => wt ℓ p.1 * ((joins v α ℓ p.1 p.2.2 p.2.1).card : ℝ≥0∞)
    with hf
  set g : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p =>
    wt ℓ p.1 * (((win v α ℓ p.2.2 p.2.1).card - 1 : ℕ) : ℝ≥0∞) with hg
  have hgm : Measurable g := (measurable_wt.comp measurable_fst).mul
    (measurable_win (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
  have hreg : ∀ᵐ t ∂vol01, Regular v α ℓ t := ae_restrict_of_ae (ae_regular hv ℓ)
  -- pointwise inequality
  have hfg : f ≤ᵐ[M] g := by
    have h1 : ∀ᵐ p ∂M, Regular v α ℓ p.2.1 :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hreg)
    filter_upwards [h1] with p hp
    by_cases hb : p.1 ∈ Ioc ℓ (2 * ℓ)
    · exact mul_le_mul_right (Nat.cast_le.2
        (joins_card_le hv hb.1 (hb.2.trans_lt hℓ2) hp p.2.2)) _
    · simp [f, g, wt, hb]
  have hF : ∫⁻ p, f p ∂M = _ := lintegral_joins_total hv (by linarith)
  have hG : ∫⁻ p, g p ∂M = _ := lintegral_win_total hℓ hℓ0 hℓ2
  have hgf : ∫⁻ p, g p ∂M ≤ ∫⁻ p, f p ∂M := by
    rw [hF, hG]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_finsetSum _ fun e _ => (measurable_chi ((MeasurableSet.const _).inter
      (measurableSet_succ e.1 e.2))).mul (measurable_wt.comp (measurable_disp _ _))]
    refine lintegral_mono_ae ?_
    filter_upwards [hreg] with t ht
    refine (lintegral_empty_le hcard hℓ0 ht).trans (Finset.sum_le_sum fun e _ => ?_)
    by_cases h : e.1 ≠ e.2 ∧ Succ v α e.1 e.2 t
    · exact mul_le_mul_right (ofReal_le_wt (H.disp_le h.2)) _
    · rw [chi_false h]; simp
  have hfin : ∫⁻ p, f p ∂M ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hfg)
    rw [hG]
    refine ENNReal.mul_ne_top lintegral_wt_ne_top ?_
    refine ne_top_of_le_ne_top one_ne_top ?_
    calc ∫⁻ t in I01, ∫⁻ z in I01, chi (win v α ℓ z t = ∅) ≤ ∫⁻ _ in I01, ∫⁻ _ in I01, 1 :=
          lintegral_mono fun t => lintegral_mono fun z => chi_le_one _
      _ = 1 := by simp
  have heq := ae_eq_of_ae_le_of_lintegral_le hfg hfin hgm.aemeasurable hgf
  have h2 : ∀ᵐ b : ℝ, b ∈ I01 → ∀ᵐ q ∂vol01.prod vol01, f (b, q) = g (b, q) :=
    (ae_restrict_iff' measurableSet_Ico).1 (Measure.ae_ae_of_ae_prod heq)
  filter_upwards [h2] with b hb hbB
  have h3 := Measure.ae_ae_of_ae_prod (hb ⟨by linarith [hbB.1], by linarith [hbB.2]⟩)
  filter_upwards [h3] with t ht
  filter_upwards [ht] with z hz
  have hw0 : wt ℓ b ≠ 0 := by
    rw [wt, indicator_of_mem hbB]; simpa using hbB.1
  have hwt : wt ℓ b ≠ ∞ := by
    rw [wt, indicator_of_mem hbB]; exact ofReal_ne_top
  exact_mod_cast (ENNReal.mul_right_inj hw0 hwt).1 hz

end Paper2
