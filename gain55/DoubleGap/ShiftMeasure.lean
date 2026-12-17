module

public import DoubleGap.ShiftGrid

@[expose] public section

/-! Averaging translations over a full grid, before removing nonunits. -/
open MeasureTheory MeasureTheory.Measure Set
noncomputable section
namespace LonelyRunner.DoubleGap

def cross (v u : ℕ) (d : ℝ) (z : UnitAddCircle) : ℝ :=
  volume.real (badArc v d ∩ ((fun x : UnitAddCircle => x+z) ⁻¹' badArc u d))

theorem cross_symm (v u : ℕ) (d : ℝ) (z : UnitAddCircle) : cross v u d z = cross u v d z := by
  let f := fun x : UnitAddCircle => -(x+z)
  have hf : MeasurePreserving f volume volume :=
    (measurePreserving_neg volume).comp (measurePreserving_add_right volume z)
  have hm : MeasurableSet (badArc v d ∩ ((fun x : UnitAddCircle => x+z) ⁻¹' badArc u d)) :=
    (measurableSet_badArc _ _).inter ((measurableSet_badArc _ _).preimage (by fun_prop))
  have he : f ⁻¹' (badArc v d ∩ ((fun x : UnitAddCircle => x+z) ⁻¹' badArc u d)) =
      badArc u d ∩ ((fun x : UnitAddCircle => x+z) ⁻¹' badArc v d) := by
    ext x
    have hh : -(x+z)+z = -x := by abel
    simp only [mem_preimage, mem_inter_iff, badArc, mem_ofPred_eq, f, hh, smul_neg, norm_neg]
    exact and_comm
  unfold cross Measure.real
  rw [← hf.measure_preimage hm.nullMeasurableSet, he]

def averagedPair (a b : ℕ) (d : ℝ) (w : UnitAddCircle) : ℝ :=
  volume.real (badArc b d ∩ shifted a d w)

theorem cross_reduce {a b g : ℕ} (hg : 0 < g) (d : ℝ) (z : UnitAddCircle) :
    cross (b*g) (a*g) d z = averagedPair a b d ((a*g) • z) := by
  have he : badArc (b*g) d ∩ ((fun x : UnitAddCircle => x+z) ⁻¹' badArc (a*g) d) =
      (fun x : UnitAddCircle => g • x) ⁻¹' (badArc b d ∩ shifted a d ((a*g) • z)) := by
    ext x
    simp only [badArc, shifted, mem_ofPred_eq, mem_inter_iff, mem_preimage, smul_add, mul_smul]
  unfold cross averagedPair Measure.real
  rw [he, (preserving_mul hg).measure_preimage
    ((measurableSet_badArc _ _).inter (shifted_meas _ _ _)).nullMeasurableSet]

private theorem cell_int (a b k : ℕ) (d : ℝ) (j r : ℕ) :
    IntervalIntegrable (cell a b k d j r) volume (-d) d := by
  let B := shifted a d (((r:ℝ)/k : ℝ) : UnitAddCircle)
  let C := (fun z : ℝ => ((((j:ℝ)+z)/b : ℝ) : UnitAddCircle)) ⁻¹' B
  have heq : cell a b k d j r = C.indicator (fun _ => (1:ℝ)) := by
    ext z
    exact (Set.indicator_comp_right (fun w : ℝ => ((((j:ℝ)+w)/b : ℝ) : UnitAddCircle))
      (s := B) (g := fun _ => (1:ℝ))).symm
  rw [heq, intervalIntegrable_iff]
  exact (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne).indicator
    ((shifted_meas _ _ _).preimage (AddCircle.measurable_mk'.comp (by fun_prop)))

local notation "φ" => sawtoothVariance

def gridFormula (a b d : ℝ) := 4*d^2 + (φ ((b+a)*d)-φ ((b-a)*d))/(a*b)

theorem volume_grid {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hc : b.Coprime a) (hbk : b.Coprime k) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2) :
    (∑ r ∈ Finset.range k, averagedPair a b d (((r:ℝ)/k : ℝ) : UnitAddCircle)) =
      gridFormula a b (k*d) / k := by
  have hs (r : ℕ) : averagedPair a b d (((r:ℝ)/k : ℝ) : UnitAddCircle) =
      (b:ℝ)⁻¹ * ∑ j ∈ Finset.range b, ∫ z in -d..d, cell a b k d j r z :=
    integral_badArc_cells hb hd hd'.le _ (shifted_meas _ _ _)
  simp_rw [hs]
  rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.sum_product']
  have hsum : (∑ w ∈ (Finset.range b) ×ˢ (Finset.range k), ∫ z in -d..d, cell a b k d w.1 w.2 z) =
      ∫ z in -d..d, floorFn (b*k*d-k*a*z) + floorFn (b*k*d+k*a*z) + 1 := by
    rw [← intervalIntegral.integral_finsetSum (f := fun w : ℕ × ℕ => cell a b k d w.1 w.2)
      (fun w _ => cell_int _ _ _ _ _ _)]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    rw [Finset.sum_product]
    exact cell_count hb hk hc hbk hd hd' z
  rw [hsum, area_pair (by positivity : 0 < (k:ℝ)*a)]
  unfold gridFormula
  rw [show ((b:ℝ)*k + k*a)*d = (b+a)*(k*d) by ring,
    show ((b:ℝ)*k - k*a)*d = (b-a)*(k*d) by ring]
  field_simp

theorem full_shift {a b k r c g : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hr : 0 < r) (hg : 0 < g) (hc : b.Coprime a) (hbk : b.Coprime k)
    (hck : k.Coprime c) (hrel : a*g = c*r) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2) :
    (∑ j ∈ Finset.range (r*k), cross (b*g) (a*g) d (((j:ℝ)/(r*k) : ℝ) : UnitAddCircle)) =
      r * (gridFormula a b (k*d) / k) := by
  have hv := residue_repeated hk hck (averagedPair a b d) r
  rw [volume_grid ha hb hk hc hbk hd hd'] at hv
  refine Eq.trans (Finset.sum_congr rfl ?_) hv
  intro j _
  rw [cross_reduce hg, ← AddCircle.coe_nsmul, nsmul_eq_mul, hrel]
  push_cast
  congr 2
  field_simp

end LonelyRunner.DoubleGap
