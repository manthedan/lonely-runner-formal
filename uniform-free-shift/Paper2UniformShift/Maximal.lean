module

public import Paper2UniformShift.Turnover
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Tactic

/-! # Two facts on subsets of the interval `(0, 2)`

A weak-type bound for the points around which a set has a large density in some interval, from
Vitali's covering lemma, and the comparison of a set with itself on `(0, 1)` and `(1, 2)`. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

/-- The points around which `E` has density more than `ε` in some rational interval. -/
def heavy (E : Set ℝ) (ε : ℝ) : Set ℝ :=
  {x | ∃ a b : ℚ, (a : ℝ) < x ∧ x < b ∧ ENNReal.ofReal (ε * (b - a)) < volume (Ioo (a : ℝ) b ∩ E)}

/-- **The weak-type bound.** -/
theorem volume_heavy_le {E : Set ℝ} {ε : ℝ} (hε : 0 < ε) (hE : volume E ≠ ∞) :
    volume (heavy E ε) ≤ ENNReal.ofReal (5 / ε) * volume E := by
  set c : ℚ × ℚ → ℝ := fun p => ((p.1 : ℝ) + p.2) / 2 with hc
  set r : ℚ × ℚ → ℝ := fun p => ((p.2 : ℝ) - p.1) / 2 with hr
  have hball : ∀ p : ℚ × ℚ, Metric.closedBall (c p) (r p) = Icc (p.1 : ℝ) p.2 := fun p => by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> simp only [hc, hr] <;> ring
  set t : Set (ℚ × ℚ) := {p | (p.1 : ℝ) < p.2 ∧
    ENNReal.ofReal (ε * (p.2 - p.1)) < volume (Ioo (p.1 : ℝ) p.2 ∩ E)} with ht
  have hR : ∀ p ∈ t, r p ≤ (volume E).toReal / ε := by
    rintro p ⟨h1, h2⟩
    have h3 : ε * ((p.2 : ℝ) - p.1) ≤ (volume E).toReal :=
      (ofReal_le_iff_le_toReal hE).1 (h2.le.trans (measure_mono inter_subset_right))
    rw [le_div_iff₀ hε]
    simp only [hr]
    nlinarith
  obtain ⟨u, hut, hdis, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall t c r _ hR 5 (by norm_num)
  have hsub : heavy E ε ⊆ ⋃ p ∈ u, Metric.closedBall (c p) (5 * r p) := by
    rintro x ⟨a, b, h1, h2, h3⟩
    obtain ⟨p, hp, h4⟩ := hcov (a, b) ⟨h1.trans h2, h3⟩
    refine mem_iUnion₂.2 ⟨p, hp, h4 ?_⟩
    rw [hball]; exact ⟨h1.le, h2.le⟩
  have hdis' : Pairwise (Function.onFun Disjoint fun p : u => Ioo (p.1.1 : ℝ) p.1.2) := by
    intro p q hpq
    have h := hdis p.2 q.2 fun h => hpq (Subtype.ext h)
    simp only [Function.onFun, hball] at h ⊢
    exact h.mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  calc volume (heavy E ε) ≤ volume (⋃ p ∈ u, Metric.closedBall (c p) (5 * r p)) := measure_mono hsub
    _ ≤ ∑' p : u, volume (Metric.closedBall (c p) (5 * r p)) := measure_biUnion_le _ u.to_countable _
    _ ≤ ∑' p : u, ENNReal.ofReal (5 / ε) * volume.restrict E (Ioo (p.1.1 : ℝ) p.1.2) := by
        refine _root_.tsum_le_tsum fun p => ?_
        show _ ≤ ENNReal.ofReal (5 / ε) * volume.restrict E (Ioo (p.1.1 : ℝ) p.1.2)
        obtain ⟨h1, h2⟩ := hut p.2
        rw [Measure.restrict_apply measurableSet_Ioo, Real.volume_closedBall]
        calc ENNReal.ofReal (2 * (5 * r p.1)) = ENNReal.ofReal (5 / ε) *
              ENNReal.ofReal (ε * (p.1.2 - p.1.1)) := by
              rw [← ofReal_mul (by positivity)]; congr 1; simp only [hr]; field_simp
          _ ≤ _ := by gcongr
    _ = ENNReal.ofReal (5 / ε) * ∑' p : u, volume.restrict E (Ioo (p.1.1 : ℝ) p.1.2) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (5 / ε) * volume E := by
        gcongr
        refine (tsum_measure_le_measure_univ (fun p => measurableSet_Ioo.nullMeasurableSet)
          fun p q h => (hdis' h).aedisjoint).trans ?_
        rw [Measure.restrict_apply_univ]

theorem min_le_two_mul {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    min (a + b) (2 - (a + b)) ≤ 2 * (b * (1 - a) + (1 - b) * a) := by
  rcases le_total (a + b) 1 with h | h
  · exact (min_le_left _ _).trans (by nlinarith [sq_nonneg (a - b)])
  · exact (min_le_right _ _).trans (by nlinarith [sq_nonneg (a - b)])

/-- **Comparing the two halves.** If membership in `E` rarely differs between a point of `(0, 1)` and a
point of `(1, 2)`, then `E` or its complement is small. -/
theorem min_volume_le {E : Set ℝ} (hE : MeasurableSet E) :
    min (volume (Ioo 0 2 ∩ E)) (volume (Ioo 0 2 \ E)) ≤
      2 * ∫⁻ b in Ioo (1 : ℝ) 2, ∫⁻ x in Ico (0 : ℝ) 1, chi (¬(x ∈ E ↔ b ∈ E)) := by
  set A := volume (Ico (0 : ℝ) 1 ∩ E) with hA
  set B := volume (Ioo (1 : ℝ) 2 ∩ E) with hB
  set A' := volume (Ico (0 : ℝ) 1 \ E) with hA'
  set B' := volume (Ioo (1 : ℝ) 2 \ E) with hB'
  have hchi : ∀ F : Set ℝ, MeasurableSet F → ∀ s : Set ℝ,
      ∫⁻ x in s, chi (x ∈ F) = volume (s ∩ F) := fun F hF s => by
    rw [lintegral_chi (P := fun x => x ∈ F) (measurableSet_setOfPred.1 hF), inter_comm]
    exact Measure.restrict_apply hF
  have h1 : ∀ b, ∫⁻ x in Ico (0 : ℝ) 1, chi (¬(x ∈ E ↔ b ∈ E))
      = chi (b ∈ E) * A' + chi (b ∈ Eᶜ) * A := by
    intro b
    by_cases hb : b ∈ E
    · rw [chi_true hb, chi_false (notMem_compl_iff.2 hb), one_mul, zero_mul, add_zero, hA',
        sdiff_eq, ← hchi _ hE.compl]
      simp only [hb, iff_true, mem_compl_iff]
    · rw [chi_false hb, chi_true (mem_compl hb), one_mul, zero_mul, zero_add, hA, ← hchi _ hE]
      simp only [hb, iff_false, not_not]
  have hm : ∀ F : Set ℝ, MeasurableSet F → Measurable fun x => chi (x ∈ F) := fun F hF =>
    measurable_chi' (measurableSet_setOfPred.1 hF)
  have h2 : ∫⁻ b in Ioo (1 : ℝ) 2, ∫⁻ x in Ico (0 : ℝ) 1, chi (¬(x ∈ E ↔ b ∈ E))
      = B * A' + B' * A := by
    simp only [h1]
    rw [lintegral_add_left ((hm _ hE).mul_const _), lintegral_mul_const _ (hm _ hE),
      lintegral_mul_const _ (hm _ hE.compl), hchi _ hE, hchi _ hE.compl, ← sdiff_eq]
  have h3 : A + A' = 1 := by rw [measure_inter_add_sdiff _ hE]; simp
  have h4 : B + B' = 1 := by rw [measure_inter_add_sdiff _ hE]; simp; norm_num
  have h5 : volume (Ioo 0 2 ∩ E) ≤ A + B := by
    have h7 : Ioo 0 2 ∩ E ⊆ ((Ico (0 : ℝ) 1 ∩ E) ∪ (Ioo 1 2 ∩ E)) ∪ {1} := ?_
    · refine (measure_mono h7).trans ((measure_union_le _ {1}).trans ?_)
      rw [Real.volume_singleton, add_zero]; exact measure_union_le _ _
    · rintro x ⟨⟨h6, h7⟩, h8⟩
      rcases lt_trichotomy x 1 with h9 | h9 | h9
      · exact .inl (.inl ⟨⟨h6.le, h9⟩, h8⟩)
      · exact .inr h9
      · exact .inl (.inr ⟨⟨h9, h7⟩, h8⟩)
  have h6 : volume (Ioo 0 2 \ E) ≤ A' + B' := by
    have h7 : Ioo 0 2 \ E ⊆ ((Ico (0 : ℝ) 1 \ E) ∪ (Ioo 1 2 \ E)) ∪ {1} := ?_
    · refine (measure_mono h7).trans ((measure_union_le _ {1}).trans ?_)
      rw [Real.volume_singleton, add_zero]; exact measure_union_le _ _
    · rintro x ⟨⟨h6, h7⟩, h8⟩
      rcases lt_trichotomy x 1 with h9 | h9 | h9
      · exact .inl (.inl ⟨⟨h6.le, h9⟩, h8⟩)
      · exact .inr h9
      · exact .inl (.inr ⟨⟨h9, h7⟩, h8⟩)
  rw [h2]
  refine (min_le_min h5 h6).trans ?_
  have nA : A ≠ ∞ := ne_top_of_le_ne_top one_ne_top (h3 ▸ le_self_add)
  have nA' : A' ≠ ∞ := ne_top_of_le_ne_top one_ne_top (h3 ▸ le_add_self)
  have nB : B ≠ ∞ := ne_top_of_le_ne_top one_ne_top (h4 ▸ le_self_add)
  have nB' : B' ≠ ∞ := ne_top_of_le_ne_top one_ne_top (h4 ▸ le_add_self)
  clear_value A A' B B'
  lift A to NNReal using nA
  lift A' to NNReal using nA'
  lift B to NNReal using nB
  lift B' to NNReal using nB'
  norm_cast at h3 h4 ⊢
  have h3' : (A : ℝ) + A' = 1 := by exact_mod_cast h3
  have h4' : (B : ℝ) + B' = 1 := by exact_mod_cast h4
  have h7 := min_le_two_mul A.coe_nonneg (by linarith [A'.coe_nonneg] : (A : ℝ) ≤ 1) B.coe_nonneg
    (by linarith [B'.coe_nonneg] : (B : ℝ) ≤ 1)
  have e1 : (A' : ℝ) = 1 - A := by linarith
  have e2 : (B' : ℝ) = 1 - B := by linarith
  rw [min_le_iff, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  rw [e1, e2]
  exact (min_le_iff.1 h7).imp id fun h8 => by linarith

end Paper2
