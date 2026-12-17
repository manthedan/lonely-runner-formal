module

public import Gain55.PairingCharge

@[expose] public section

/-!
The charge identities (1). At a covered time exactly one hit has no slower hit beside it, and
exactly one lifted interval has no later right endpoint beside it. Hence each of the charges
c⁺ and c^→ sums to ∫(X-1)₊ = η + δ over V. Both are at most the ordinary charge.
-/

open MeasureTheory Set
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n : ℝ} {V S : Finset ℕ} {v : ℕ}

private theorem charge_hit_arc {t : ℝ} {v : ℕ} :
    (∃ i, PairingHit n v i t) ↔ (t : UnitAddCircle) ∈ badArc v (rad n) := by
  rw [pairing_hit_iff_round]
  change distZ (v * t) ≤ rad n ↔ ‖v • (t : UnitAddCircle)‖ ≤ rad n
  rw [distZ_eq_norm, ← nsmul_eq_mul, AddCircle.coe_nsmul]

/-- In a finite set with distinct keys, all but one element lie below another one. -/
private theorem charge_below {K : Type*} [LinearOrder K] (H : Finset ℕ) (key : ℕ → K)
    (hk : Set.InjOn key H) :
    (H.filter fun v => ∃ u ∈ H, key v < key u).card = H.card - 1 := by
  rcases H.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨m,hm,hmax⟩ := H.exists_max_image key hne
  have : (H.filter fun v => ∃ u ∈ H, key v < key u) = H.erase m := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hv,u,hu,h⟩
      exact ⟨fun e => absurd (hmax u hu) (not_le.mpr (e ▸ h)), hv⟩
    · rintro ⟨hne,hv⟩
      exact ⟨hv,m,hm,lt_of_le_of_ne (hmax v hv) fun e => hne (hk hv hm e)⟩
  rw [this, Finset.card_erase_of_mem hm]

open Classical in
/-- A payment rule that omits exactly one hit at every covered time sums to ∫(X-1)₊. -/
private theorem charge_total {P : ℕ → ℤ → ℝ → Prop}
    (hP : ∀ v ∈ V, PairingPeriodic v (P v))
    (hcount : ∀ t : ℝ, (V.filter fun v => ∃ i, PairingHit n v i t ∧ P v i t).card =
      (V.filter fun v => ∃ i, PairingHit n v i t).card - 1) :
    ∑ v ∈ V, pairingCharge n v (P v) = av (surplus n V) := by
  let E (v : ℕ) : Set ℝ := {t | ∃ i, PairingHit n v i t ∧ P v i t}
  have hE (v) (hv : v ∈ V) : MeasurableSet (E v) := by
    have : E v = ⋃ i, {t | PairingHit n v i t} ∩ {t | P v i t} := by ext t; simp [E]
    rw [this]
    exact .iUnion fun i => (PairingHit.measurableSet n v i).inter ((hP v hv).meas i)
  have hc (v) (hv : v ∈ V) :
      pairingCharge n v (P v) = ∫ t in Ioc (0:ℝ) (0+1), (E v).indicator (fun _ => (1:ℝ)) t := by
    rw [integral_indicator (hE v hv), setIntegral_const, smul_eq_mul, mul_one, zero_add,
      measureReal_def, Measure.restrict_apply (hE v hv), pairingCharge, measureReal_def]
    congr 1
    rw [inter_comm]
    change volume (Icc (0:ℝ) 1 ∩ E v) = _
    exact measure_congr (ae_eq_set_inter Ioc_ae_eq_Icc.symm .rfl)
  have hpt (t : ℝ) : ∑ v ∈ V, (E v).indicator (fun _ => (1:ℝ)) t =
      surplus n V (t : UnitAddCircle) := by
    have h₁ : ∑ v ∈ V, (E v).indicator (fun _ => (1:ℝ)) t =
        ((V.filter fun v => ∃ i, PairingHit n v i t).card - 1 : ℕ) := by
      rw [← hcount t, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [E, Set.indicator_apply]
    have h₂ : X n V (t : UnitAddCircle) = (V.filter fun v => ∃ i, PairingHit n v i t).card := by
      rw [X, sf_sum_apply, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [arc_apply, Set.indicator_apply, charge_hit_arc]
    rw [h₁, surplus, sub_apply, cov_apply, h₂]
    rcases Nat.eq_zero_or_pos (V.filter fun v => ∃ i, PairingHit n v i t).card with h|h
    · simp [h]
    · rw [Nat.cast_sub h, min_eq_left (by exact_mod_cast h), Nat.cast_one]
  rw [Finset.sum_congr rfl hc, ← integral_finsetSum]
  · simp_rw [hpt]
    exact UnitAddCircle.integral_preimage 0 _
  · intro v hv
    exact (integrable_const (1:ℝ)).indicator (hE v hv)

/-- At most one lift of an interval contains a given time. -/
theorem charge_hit_unique (hn : 1 < n) {t : ℝ} {i j : ℤ} (hi : PairingHit n v i t)
    (hj : PairingHit n v j t) : i = j := by
  have hd : 1/(2*n) < 1/2 := by gcongr; linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp hi
  obtain ⟨h₃,h₄⟩ := abs_le.mp hj
  have h₅ : (i:ℝ) < j + 1 := by linarith
  have h₆ : (j:ℝ) < i + 1 := by linarith
  norm_cast at h₅ h₆
  omega

/-- (1) for c⁺, before inserting the mass of V. -/
theorem charge_slower_total (n : ℝ) (V : Finset ℕ) :
    ∑ v ∈ V, pairingCharge n v (pairingPaidSlower n V v) = av (surplus n V) := by
  classical
  refine charge_total (P := fun v => pairingPaidSlower n V v)
    (fun v _ => pairingPaidSlower_periodic n V v) fun t => ?_
  have h := charge_below (V.filter fun v => ∃ i, PairingHit n v i t) OrderDual.toDual
    (OrderDual.toDual.injective.injOn)
  rw [← h, Finset.filter_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter, pairingPaidSlower, OrderDual.toDual_lt_toDual]
  grind

/-- (1) for c^→, before inserting the mass of V. -/
theorem charge_later_total (hn : 1 < n) (hV : ∀ u ∈ V, 0 < u) :
    ∑ v ∈ V, pairingCharge n v (pairingPaidLater n V v) = av (surplus n V) := by
  classical
  refine charge_total (P := fun v => pairingPaidLater n V v)
    (fun v hv => pairingPaidLater_periodic n hV (hV v hv)) fun t => ?_
  let c (v : ℕ) : ℤ := if h : ∃ i, PairingHit n v i t then h.choose else 0
  have hc (v : ℕ) (i : ℤ) (h : PairingHit n v i t) : c v = i := by
    have h' : ∃ i, PairingHit n v i t := ⟨i,h⟩
    simp only [c, dite_eq_left h']
    exact charge_hit_unique hn h'.choose_spec h
  have h := charge_below (V.filter fun v => ∃ i, PairingHit n v i t)
    (fun v => toLex (pairingPoint n v (c v) 1, v))
    (fun v _ u _ e => (Prod.ext_iff.mp (toLex.injective e)).2)
  rw [← h, Finset.filter_filter]
  congr 1
  ext v
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_filter, pairingPaidLater, Prod.Lex.toLex_lt_toLex]
  refine and_congr_right fun hv => ?_
  constructor
  · rintro ⟨i,hi,u,hu,hne,m,hm,h⟩
    exact ⟨⟨i,hi⟩,u,⟨hu,m,hm⟩,by rwa [hc v i hi, hc u m hm]⟩
  · rintro ⟨⟨i,hi⟩,u,⟨hu,m,hm⟩,h⟩
    rw [hc v i hi, hc u m hm] at h
    refine ⟨i,hi,u,hu,?_,m,hm,h⟩
    rintro rfl
    obtain rfl := charge_hit_unique hn hi hm
    simp at h

/-- (1): the charges c⁺ sum to η + δ. -/
theorem Almost.charge_slower_sum (H : Almost n V) :
    ∑ v ∈ V, pairingCharge n v (pairingPaidSlower n V v) = 0.055 + holes n V := by
  rw [charge_slower_total, H.sur]

/-- (1): the charges c^→ sum to η + δ. -/
theorem Almost.charge_later_sum (H : Almost n V) :
    ∑ v ∈ V, pairingCharge n v (pairingPaidLater n V v) = 0.055 + holes n V := by
  rw [charge_later_total (by linarith [H.large]) H.pos, H.sur]

/-- A stronger payment condition gives a smaller charge. -/
theorem pairingCharge_mono {P Q : ℤ → ℝ → Prop} (h : ∀ i t, P i t → Q i t) :
    pairingCharge n v P ≤ pairingCharge n v Q :=
  measureReal_mono (fun _ ⟨ht,i,hi,hp⟩ => ⟨ht,i,hi,h i _ hp⟩)
    (measure_ne_top_of_subset (s := Icc (0 : ℝ) 1) (fun _ h => h.1) measure_Icc_lt_top.ne)

theorem pairingCharge_nonneg {P : ℤ → ℝ → Prop} : 0 ≤ pairingCharge n v P := measureReal_nonneg

/-- c_v⁺ ≤ c_v. -/
theorem charge_slower_le_row (hv : v ∈ V) :
    pairingCharge n v (pairingPaidSlower n V v) ≤ row n V v := by
  rw [← pairingCharge_eq_row hv]
  exact pairingCharge_mono fun _ _ ⟨u,hu,h,hm⟩ => ⟨u,hu,h.ne,hm⟩

/-- c_v^→ ≤ c_v. -/
theorem charge_later_le_row (hv : v ∈ V) :
    pairingCharge n v (pairingPaidLater n V v) ≤ row n V v := by
  rw [← pairingCharge_eq_row hv]
  exact pairingCharge_mono fun _ _ ⟨u,hu,h,m,hm,_⟩ => ⟨u,hu,h,m,hm⟩

/-- The ordinary charges of S sum to C_S. -/
theorem charge_paid_sum (hS : S ⊆ V) :
    ∑ v ∈ S, pairingCharge n v (pairingPaid n V v) = charge n V S := by
  rw [charge_eq]
  exact Finset.sum_congr rfl fun v hv => pairingCharge_eq_row (hS hv) n

/-- Over a subset, the charges c⁺ sum to at most min(C_S, η + δ). -/
theorem Almost.charge_slower_le (H : Almost n V) (hS : S ⊆ V) :
    ∑ v ∈ S, pairingCharge n v (pairingPaidSlower n V v) ≤
      min (charge n V S) (0.055 + holes n V) := by
  refine le_min ?_ ?_
  · rw [charge_eq]
    exact Finset.sum_le_sum fun v hv => charge_slower_le_row (hS hv)
  · rw [← H.charge_slower_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => pairingCharge_nonneg

/-- Over a subset, the charges c^→ sum to at most min(C_S, η + δ). -/
theorem Almost.charge_later_le (H : Almost n V) (hS : S ⊆ V) :
    ∑ v ∈ S, pairingCharge n v (pairingPaidLater n V v) ≤
      min (charge n V S) (0.055 + holes n V) := by
  refine le_min ?_ ?_
  · rw [charge_eq]
    exact Finset.sum_le_sum fun v hv => charge_later_le_row (hS hv)
  · rw [← H.charge_later_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => pairingCharge_nonneg

/-- The first identity of (1), in terms of the unclipped J' = ∫(X-2)₊. -/
theorem Almost.charge_total_eq (H : Almost n V) :
    charge n V V = 2*0.055 + 2*holes n V - av (third n V) := by
  rw [charge_identity, H.sur]; ring

end LonelyRunner.Gain55
