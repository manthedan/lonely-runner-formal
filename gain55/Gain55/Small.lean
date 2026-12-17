module

public import DoubleGap.Grid

@[expose] public section

/-! The single-row estimate adapted from DoubleGap.Small, with the radius
range enlarged to cover the 5.5 percent threshold, including the case
of two speeds. -/

open MeasureTheory Set
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap

local notation "φ" => sawtoothVariance

private theorem arc_inclusion {n : ℝ} {g u b : ℕ} (_hn : 0 < n) (hb : 0 < b) (hgu : g ∣ u)
    (hu : u/g ≤ b) : badArc g (rad n / b) ⊆ badArc u (rad n) := by
  intro t ht
  have h : ‖g • t‖ ≤ rad n / b := ht
  change ‖u • t‖ ≤ rad n
  rw [← Nat.div_mul_cancel hgu, mul_smul]
  apply norm_nsmul_le.trans
  refine le_trans (mul_le_mul (by exact_mod_cast hu : ((u/g:ℕ):ℝ) ≤ b) h (norm_nonneg _) (by positivity)) ?_
  exact le_of_eq (by field_simp)

theorem pair_lo {n : ℝ} {v u : ℕ} (hn : 1.8 ≤ n) (hu : 0 < u) (huv : u ≤ v) :
    1/(2*(n:ℝ)^2) ≤ volume.real (badArc v (rad n) ∩ badArc u (rad n)) := by
  let g := u.gcd v
  let a := u/g
  let b := v/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) hg
  have hab : a ≤ b := Nat.div_le_div_right huv
  have hb : 0 < b := ha.trans_le hab
  have hn' : (1.8:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < rad n := by unfold rad; positivity
  have hd' : rad n < 1/2 := by unfold rad; field_simp; linarith
  have hnn : 0 < n := by linarith
  rcases le_total (b:ℝ) (2*n) with h|h
  · have hs : badArc g (rad n / b) ⊆ badArc v (rad n) ∩ badArc u (rad n) :=
      Set.subset_inter (arc_inclusion hnn hb (Nat.gcd_dvd_right _ _) le_rfl)
        (arc_inclusion hnn hb (Nat.gcd_dvd_left _ _) hab)
    refine le_trans ?_ (measureReal_mono hs)
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
    have hh : 2*(rad n / b) ≤ 1 := by field_simp; linarith
    rw [Measure.real, volume_badArc hg, min_eq_right hh, ENNReal.toReal_ofReal (by positivity)]
    have hb2 : (b:ℝ) ≤ 2*n := by exact_mod_cast h
    unfold rad
    field_simp
    linarith
  · have hb2 : 2*(n:ℝ) ≤ b := by exact_mod_cast h
    have he := variance_lip (((b:ℝ)-a)*rad n) (((b:ℝ)+a)*rad n)
    rw [show ((b:ℝ)-a)*rad n-((b:ℝ)+a)*rad n = -(2*a*rad n) by ring,
      abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2*(a:ℝ)*rad n)] at he
    rw [pair_overlap hu huv hd.le hd']
    change _ ≤ 4*rad n^2 + (φ (((b:ℝ)+a)*rad n)-φ (((b:ℝ)-a)*rad n))/(a*b)
    refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right
        (show -(2*a*rad n) ≤ φ (((b:ℝ)+a)*rad n)-φ (((b:ℝ)-a)*rad n) by linarith) (by positivity)))
    unfold rad
    field_simp
    linarith

theorem min_size {V : Finset ℕ} {n : ℝ} (hn : 1.8 ≤ n) (hc : fracN n V ≤ 1.055) (hV : 2 ≤ V.card)
    (hp : posSpeeds V) (hD : holes n V ≤ 0.00000000000001) : 8 ≤ n := by
  have hn' : (1.8:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < rad n := by unfold rad; positivity
  have hd' : rad n < 1/2 := by unfold rad; field_simp; linarith
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
  let B := badArc v (rad n)
  let X (t : UnitAddCircle) := hitCount V (rad n) t
  let E (t : UnitAddCircle) := ((X t-1 : ℕ):ℝ)
  have hm : MeasurableSet B := measurableSet_badArc _ _
  have hi : Integrable (fun t => (X t : ℝ)) := excess_integrable_zero V _
  have he : Integrable E := integrable_excess V (rad n) 1
  have pint : (∫ t in B, (X t : ℝ)) ≤ volume.real B + excess n V := by
    have hup : (∫ t in B, (X t : ℝ)) ≤ ∫ t in B, (1:ℝ) + E t := by
      apply integral_mono hi.integrableOn (integrableOn_const (by finiteness) |>.add he.integrableOn)
      intro t
      change (X t:ℝ) ≤ 1 + ((X t-1:ℕ):ℝ)
      exact_mod_cast (show X t ≤ 1 + (X t-1) by omega)
    rw [integral_add (integrable_const (1:ℝ)) (he.integrableOn (s := B)),
      setIntegral_const, smul_eq_mul, mul_one] at hup
    apply hup.trans
    apply add_le_add le_rfl
    have hz : (∫ t in B, E t) ≤ ∫ t, E t := by
      rw [← integral_indicator hm]
      apply integral_mono (he.indicator hm) he
      intro t
      by_cases ht : t ∈ B
      · simp [ht]
      · simp [ht, E]
    exact hz
  change (∫ t in B, (hitCount V (rad n) t : ℝ)) ≤ _ at pint
  rw [integral_hitCount_on _ _ _ hm, ← Finset.sum_erase_add _ _ hv,
    show B ∩ badArc v (rad n) = B from inter_self B, add_comm (volume.real B),
    add_le_add_iff_right] at pint
  have hlow : (∑ _u ∈ V.erase v, 1/(2*(n:ℝ)^2)) ≤
      ∑ u ∈ V.erase v, volume.real (B ∩ badArc u (rad n)) := by
    apply Finset.sum_le_sum
    intro u h
    have hu := hp u (Finset.mem_erase.mp h).2
    rcases le_total u v with huv|huv
    · exact pair_lo hn hu huv
    · rw [inter_comm]; exact pair_lo hn (hp v hv) huv
  have h := hlow.trans pint
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hv, Nat.cast_sub (by omega),
    Nat.cast_one, excess, excessMass_one V hp hd.le hd'.le] at h
  have he : volume.real (uncovered V (rad n)) ≤ 0.00000000000001 := hD
  by_contra! h'
  unfold fracN at hc
  rw [div_le_iff₀ (by linarith : 0 < n)] at hc
  unfold rad at h he
  field_simp at h
  nlinarith only [h,hn,h',mul_le_mul_of_nonneg_left he (sq_nonneg n),
    mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 2*n-1 by linarith),
    mul_nonneg (sub_nonneg.mpr h'.le) (sub_nonneg.mpr hn)]

end LonelyRunner.Gain55
