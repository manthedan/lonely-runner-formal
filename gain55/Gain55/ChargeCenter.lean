module

public import Gain55.ChargeCount

@[expose] public section

/-!
The interval argument of (4) on an arbitrary set of primary centers. Section 5 needs it on
the centers i/v with p ∣ i and on the remaining ones, with a different profile on each class.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace LonelyRunner.Gain55

variable {N α r : ℝ} {F q : ℝ → ℝ} {V : Finset ℕ} {v : ℕ} {σ : ℤ}

/-- The length of the unpaid parameters at one center whose outside point no speed covers. -/
def chargeCenter (N : ℝ) (V : Finset ℕ) (v : ℕ) (i : ℤ) (q : ℝ → ℝ) (r : ℝ) (σ : ℤ)
    (P : ℤ → ℝ → Prop) : ℝ :=
  volume.real {b ∈ Icc (0:ℝ) 1 |
    ¬ P i (pairingPoint N v i (σ*(1-r*b))) ∧
      ∀ u ∈ V, ¬ ∃ m, PairingHit N u m (pairingPoint N v i (σ*(1+q b)))}

theorem chargeCenter_nonneg {i : ℤ} {P : ℤ → ℝ → Prop} :
    0 ≤ chargeCenter N V v i q r σ P := measureReal_nonneg

/-- The error of Lemma 1 is the sum over the centers. -/
theorem pairingError_charge_center (N : ℝ) (V : Finset ℕ) (v : ℕ) (q : ℝ → ℝ) (α r : ℝ) (σ : ℤ)
    (P : ℤ → ℝ → Prop) : pairingError N V v q α r σ P =
      α/(N*v) * ∑ i ∈ Finset.range v, chargeCenter N V v i q r σ P := rfl

/-- The length of the parameters at one center whose inside point is paid. -/
def chargePaid (N : ℝ) (v : ℕ) (i : ℤ) (r : ℝ) (σ : ℤ) (P : ℤ → ℝ → Prop) : ℝ :=
  volume.real {b ∈ Icc (0:ℝ) 1 | P i (pairingPoint N v i (σ*(1-r*b)))}

theorem chargePaid_nonneg {i : ℤ} {P : ℤ → ℝ → Prop} : 0 ≤ chargePaid N v i r σ P :=
  measureReal_nonneg

/-- The paid hits inside the lifted interval with center i/v. -/
def chargeHit (N : ℝ) (v : ℕ) (P : ℤ → ℝ → Prop) (i : ℤ) : ℝ :=
  volume.real {t | PairingHit N v i t ∧ P i t}

private theorem charge_unit_ne {Q : ℝ → Prop} : volume {b ∈ Icc (0:ℝ) 1 | Q b} ≠ ∞ :=
  (measure_ne_top_of_subset (s := Icc (0 : ℝ) 1) (fun _ h => h.1) measure_Icc_lt_top.ne)

/-- On a set I of centers: paid inside points, uncovered outside points and partners
account for the whole unit of every center. -/
theorem charge_class_row (hσ : σ = 1 ∨ σ = -1) (hN : 2 < N) (hV : ∀ u ∈ V, 0 < u)
    (hv : v ∈ V) (hF : PairingProfile F α) (hq : PairingInverse F q α)
    (P : ℤ → ℝ → Prop)
    (hP : ∀ (i : ℤ) (b : ℝ), 0 < q b → ¬ P i (pairingPoint N v i (σ*(1-r*b))) →
      ∀ w ∈ V.erase v, ∀ m, PairingHit N w m (pairingPoint N v i (σ*(1+q b))) →
        ¬ PairingHit N w m (pairingPoint N v i (σ*(1-r*b))))
    (I : Finset ℕ) (T : ℕ → ℝ) (hT : ∀ w ∈ V.erase v, 0 ≤ T w)
    (hA : ∀ w ∈ V.erase v,
      ∑ i ∈ I, ∑' m, volume (pairingPartner N q r σ v w i m) = ENNReal.ofReal (T w)) :
    (I.card:ℝ) ≤ ∑ i ∈ I, chargePaid N v i r σ P + ∑ i ∈ I, chargeCenter N V v i q r σ P +
      ∑ w ∈ V.erase v, T w := by
  have hv' := hV v hv
  have hone (i : ℕ) : (1:ℝ≥0∞) ≤ ENNReal.ofReal (chargePaid N v i r σ P) +
      ENNReal.ofReal (chargeCenter N V v i q r σ P) +
      ∑ w ∈ V.erase v, ∑' m, volume (pairingPartner N q r σ v w i m) := by
    have hsub : Ioc (0:ℝ) 1 ⊆ ({b ∈ Icc (0:ℝ) 1 | P i (pairingPoint N v i (σ*(1-r*b)))} ∪
        {b ∈ Icc (0:ℝ) 1 | ¬ P i (pairingPoint N v i (σ*(1-r*b))) ∧
          ∀ u ∈ V, ¬ ∃ m, PairingHit N u m (pairingPoint N v i (σ*(1+q b)))}) ∪
        ⋃ w ∈ V.erase v, ⋃ m, pairingPartner N q r σ v w i m := by
      intro b hb
      have hb' := Ioc_subset_Icc_self hb
      have ha : 0 < q b := by
        by_contra! h
        have := hq.eq b hb'
        rw [hF.left _ h] at this
        exact (mul_pos hF.pos hb.1).ne this
      by_cases hp : P i (pairingPoint N v i (σ*(1-r*b)))
      · exact Or.inl (Or.inl ⟨hb',hp⟩)
      by_cases he : ∀ u ∈ V, ¬ ∃ m, PairingHit N u m (pairingPoint N v i (σ*(1+q b)))
      · exact Or.inl (Or.inr ⟨hb',hp,he⟩)
      push Not at he
      obtain ⟨w,hw,m,hm⟩ := he
      have hwv : w ∈ V.erase v := by
        refine Finset.mem_erase.mpr ⟨?_,hw⟩
        rintro rfl
        exact pairing_outside_misses hσ hN hv' ha (hq.maps b hb').2 i m hm
      exact Or.inr (mem_biUnion hwv (mem_iUnion.mpr ⟨m,hb',hm,hP i b ha hp w hwv m hm⟩))
    have := measure_mono (μ := volume) hsub
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one] at this
    rw [chargePaid, chargeCenter, ofReal_measureReal charge_unit_ne,
      ofReal_measureReal charge_unit_ne]
    refine this.trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_))
    exact (measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun w _ => measure_iUnion_le _)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ I) => hone i
  have h₁ : 0 ≤ ∑ i ∈ I, chargePaid N v i r σ P := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have h₂ : 0 ≤ ∑ i ∈ I, chargeCenter N V v i q r σ P :=
    Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have h₃ := Finset.sum_nonneg hT
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (t := V.erase v),
    Finset.sum_congr rfl hA, ← ENNReal.ofReal_sum_of_nonneg hT,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => chargePaid_nonneg,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => chargeCenter_nonneg,
    ← ENNReal.ofReal_add h₁ h₂, ← ENNReal.ofReal_add (add_nonneg h₁ h₂) h₃,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg h₁ h₂) h₃)] at hsum
  exact hsum

/-! ### The charge at one center -/

private theorem charge_affine {a : ℝ} (ha : a ≠ 0) (c : ℝ) (A : Set ℝ) :
    volume.real ((fun s => a*s+c) ⁻¹' A) = |a⁻¹| * volume.real A := by
  have : volume ((fun s => a*s+c) ⁻¹' A) = ENNReal.ofReal |a⁻¹| * volume A := by
    rw [← measure_preimage_add_right volume c A, ← Real.volume_preimage_mul_left ha]
    rfl
  rw [measureReal_def, this, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    measureReal_def]

private theorem charge_point_self (hN : 0 < N) (hv : 0 < v) (i : ℤ) (s : ℝ) :
    PairingHit N v i (pairingPoint N v i s) ↔ s ∈ Icc (-1:ℝ) 1 := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  rw [PairingHit, pairingPoint, mul_div_cancel₀ _ hv'.ne', add_sub_cancel_left, abs_div,
    abs_of_pos (by linarith : 0 < 2*N), div_le_div_iff_of_pos_right (by linarith), abs_le, mem_Icc]

private theorem charge_segment (hN : 0 < N) (hv : 0 < v) (P : ℤ → ℝ → Prop) (i : ℤ) :
    volume.real {s ∈ Icc (-1:ℝ) 1 | P i (pairingPoint N v i s)} =
      2*N*v * chargeHit N v P i := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hc : 0 < (2*N*v)⁻¹ := by positivity
  have h := charge_affine hc.ne' ((i:ℝ)/v) {t | PairingHit N v i t ∧ P i t}
  rw [inv_inv, abs_of_pos (by positivity)] at h
  rw [chargeHit, ← h]
  congr 1
  ext s
  have e : (2*N*v)⁻¹*s + (i:ℝ)/v = pairingPoint N v i s := by unfold pairingPoint; field_simp; ring
  simp only [mem_preimage, mem_ofPred_eq, e, charge_point_self hN hv]

/-- For r = 2 the inside point traverses the entire primary interval. -/
theorem chargePaid_two (hN : 0 < N) (hv : 0 < v) (P : ℤ → ℝ → Prop) (i : ℤ) :
    chargePaid N v i 2 1 P = N*v*chargeHit N v P i := by
  have h := charge_affine (by norm_num : (-2:ℝ) ≠ 0) 1
    {s ∈ Icc (-1:ℝ) 1 | P i (pairingPoint N v i s)}
  rw [charge_segment hN hv] at h
  have e : N*v*chargeHit N v P i = |(-2:ℝ)⁻¹| * (2*N*v * chargeHit N v P i) := by
    norm_num [abs_of_pos]; ring
  rw [e, ← h, chargePaid]
  congr 1
  ext b
  have e : ((1:ℤ):ℝ)*(1-2*b) = -2*b+1 := by push_cast; ring
  rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, e]
  refine and_congr_left fun _ => ?_
  simp only [mem_Icc]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

/-- For r = 1 the two halves together traverse it. -/
theorem chargePaid_one (hN : 0 < N) (hv : 0 < v) (P : ℤ → ℝ → Prop) (i : ℤ) :
    chargePaid N v i 1 1 P + chargePaid N v i 1 (-1) P ≤ 2*N*v*chargeHit N v P i := by
  rw [← charge_segment hN hv]
  let A : Set ℝ := {s ∈ Icc (-1:ℝ) 1 | P i (pairingPoint N v i s)}
  have hfin : volume A ≠ ∞ := (measure_ne_top_of_subset (s := Icc (-1 : ℝ) 1) (fun _ h => h.1) measure_Icc_lt_top.ne)
  have h₁ := charge_affine (by norm_num : (-1:ℝ) ≠ 0) 1 (A ∩ Ici 0)
  have h₂ := charge_affine (one_ne_zero (α := ℝ)) (-1) (A ∩ Iic 0)
  have e₁ : {b ∈ Icc (0:ℝ) 1 | P i (pairingPoint N v i (((1:ℤ):ℝ)*(1-1*b)))} =
      (fun s => -1*s+1) ⁻¹' (A ∩ Ici 0) := by
    ext b
    have e : ((1:ℤ):ℝ)*(1-1*b) = -1*b+1 := by push_cast; ring
    simp only [A, mem_preimage, mem_inter_iff, mem_ofPred_eq, e, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨⟨h,h'⟩,hp⟩
      exact ⟨⟨⟨by linarith, by linarith⟩,hp⟩,by linarith⟩
    · rintro ⟨⟨⟨h,h'⟩,hp⟩,h₀⟩
      exact ⟨⟨by linarith,by linarith⟩,hp⟩
  have e₂ : {b ∈ Icc (0:ℝ) 1 | P i (pairingPoint N v i (((-1:ℤ):ℝ)*(1-1*b)))} =
      (fun s => 1*s+(-1)) ⁻¹' (A ∩ Iic 0) := by
    ext b
    have e : ((-1:ℤ):ℝ)*(1-1*b) = 1*b+(-1) := by push_cast; ring
    simp only [A, mem_preimage, mem_inter_iff, mem_ofPred_eq, e, mem_Icc, mem_Iic]
    constructor
    · rintro ⟨⟨h,h'⟩,hp⟩
      exact ⟨⟨⟨by linarith, by linarith⟩,hp⟩,by linarith⟩
    · rintro ⟨⟨⟨h,h'⟩,hp⟩,h₀⟩
      exact ⟨⟨by linarith,by linarith⟩,hp⟩
  rw [chargePaid, chargePaid, e₁, e₂, h₁, h₂]
  norm_num only [inv_one, inv_neg, abs_neg, abs_one, one_mul]
  have h₃ : volume.real (A ∩ Iic 0) ≤ volume.real (A \ Ici 0) := by
    refine ENNReal.toReal_mono (measure_ne_top_of_subset sdiff_subset hfin) ?_
    have hsub : A ∩ Iic 0 ⊆ (A \ Ici 0) ∪ {0} := fun s hs => by
      rcases (mem_Iic.mp hs.2).lt_or_eq with h|h
      · exact Or.inl ⟨hs.1, not_le.mpr h⟩
      · exact Or.inr h
    refine ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq ?_
    rw [Real.volume_singleton, add_zero]
  have h₄ := measureReal_inter_add_sdiff (μ := volume) (s := A)
    (measurableSet_Ici (a := (0:ℝ))) hfin
  change _ ≤ volume.real A
  linarith

theorem chargeHit_nonneg {P : ℤ → ℝ → Prop} {i : ℤ} : 0 ≤ chargeHit N v P i := measureReal_nonneg

/-- The charge of v is the sum of its charges at the centers i/v with 0 ≤ i < v. -/
theorem chargeHit_sum (hN : 1 < N) (hv : 0 < v) {P : ℤ → ℝ → Prop} (hP : PairingPeriodic v P) :
    ∑ i ∈ Finset.range v, chargeHit N v P i = pairingCharge N v P := by
  have h := pairingCharge_eq hN hv hP
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hfin (i : ℤ) : volume {t | PairingHit N v i t ∧ P i t} ≠ ∞ := by
    refine ((measure_mono (t := Icc (((i:ℝ) - 1/(2*N))/v) (((i:ℝ) + 1/(2*N))/v)) ?_).trans_lt
      measure_Icc_lt_top).ne
    rintro t ⟨ht,-⟩
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht
    rw [mem_Icc, div_le_iff₀ hv', le_div_iff₀ hv']
    constructor <;> linarith
  have e : pairingCharge N v P = (ENNReal.ofReal (pairingCharge N v P)).toReal :=
    (ENNReal.toReal_ofReal measureReal_nonneg).symm
  rw [e, h, ENNReal.toReal_sum (f := fun i : ℕ => volume {t | PairingHit N v i t ∧ P i t})
    fun i _ => hfin i]
  rfl

end LonelyRunner.Gain55
