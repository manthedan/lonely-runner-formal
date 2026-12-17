module

public import Gain55.Setup
public import Gain55.PairingGeometry

@[expose] public section

/-! Identify the ordinary charge in (4) with the row used for the prime-power estimates. -/
open MeasureTheory Set
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

private theorem pairing_hit_arc {n t : ℝ} {v : ℕ} :
    (∃ i, PairingHit n v i t) ↔ (t : UnitAddCircle) ∈ badArc v (rad n) := by
  rw [pairing_hit_iff_round]
  change distZ (v * t) ≤ rad n ↔ ‖v • (t : UnitAddCircle)‖ ≤ rad n
  rw [distZ_eq_norm, ← nsmul_eq_mul, AddCircle.coe_nsmul]

theorem pairingCharge_eq_row {V : Finset ℕ} {v : ℕ} (hv : v ∈ V) (n : ℝ) :
    pairingCharge n v (pairingPaid n V v) = row n V v := by
  let B := badArc v (rad n) ∩ (⋃ u ∈ V.erase v, badArc u (rad n))
  have hB : MeasurableSet B := (measurableSet_badArc _ _).inter
    (MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun _ => measurableSet_badArc _ _)
  have hvol : pairingCharge n v (pairingPaid n V v) = volume.real B := by
    unfold pairingCharge Measure.real
    rw [AddCircle.add_projection_respects_measure 1 0 hB]
    congr 1
    apply measure_congr
    filter_upwards [Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := 1)] with t ht
    simp only [B, pairingPaid, mem_inter_iff, mem_preimage, zero_add,
      mem_iUnion, Finset.mem_erase, ht, exists_and_right, pairing_hit_arc]
    grind
  have pointwise (t : UnitAddCircle) :
      (arc n v * multi n V) t = B.indicator (fun _ => (1:ℝ)) t := by
    rw [mul_apply, arc_apply]
    by_cases hh : t ∈ badArc v (rad n)
    · rw [indicator_of_mem hh, one_mul]
      by_cases hu : ∃ u ∈ V.erase v, t ∈ badArc u (rad n)
      · rw [indicator_of_mem (show t ∈ B from ⟨hh, by simpa only [mem_iUnion, exists_prop] using hu⟩)]
        obtain ⟨u, hu, ht⟩ := hu
        have hx : 2 ≤ X n V t := by
          have h := X_mono n (show ({u,v} : Finset ℕ) ⊆ V from
            Finset.insert_subset (Finset.mem_of_mem_erase hu) (Finset.singleton_subset_iff.mpr hv)) t
          simpa [X, sf_sum_apply, Finset.ne_of_mem_erase hu, arc_apply, ht, hh,
            one_add_one_eq_two] using h
        rcases multi_cases n V t with h|h|h
        · linarith [h.1]
        · linarith [h.1]
        · exact h.2
      · rw [indicator_of_notMem (show t ∉ B from fun h => hu (by simpa only [mem_iUnion, exists_prop] using h.2))]
        have hx : X n V t = 1 := by
          rw [X, sf_sum_apply, ← Finset.add_sum_erase V _ hv]
          rw [Finset.sum_eq_zero (fun u h => by
            rw [arc_apply, indicator_of_notMem (fun ht => hu ⟨u,h,ht⟩)])]
          simp [arc_apply, hh]
        rcases multi_cases n V t with h|h|h
        · exact h.2
        · exact h.2
        · linarith [h.1]
    · rw [indicator_of_notMem hh, zero_mul, indicator_of_notMem (show t ∉ B from fun h => hh h.1)]
  rw [hvol]
  change volume.real B = ∫ t, (arc n v * multi n V) t
  simp_rw [pointwise]
  rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]

/-- Apply the ordinary row inequality directly to the small-hole hypothesis. -/
theorem Almost.pairing_row_bound {V : Finset ℕ} {v : ℕ} {n α : ℝ} {F : ℝ → ℝ}
    (H : Almost n V) (hv : v ∈ V) (hF : PairingProfile F α) :
    α/n ≤ α * row n V v +
      (∑ w ∈ V.erase v, pairingR F α 1 (pairingX n v w) (pairingY n v w))/n^2 +
      (pairingError n V v (pairingInv F α) α 1 1 (pairingPaid n V v) +
       pairingError n V v (pairingInv F α) α 1 (-1) (pairingPaid n V v))/2 := by
  rw [← pairingCharge_eq_row hv]
  exact interval_pairing (by linarith [H.large]) H.pos hv hF hF.inverse

end LonelyRunner.Gain55
