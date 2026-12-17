module

public import Gain55.TransportCount
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

/-!
The transported error (4a) of §3. Only the slowest speed at a repeated center has unpaid
inside points, for all three payment rules (TransportPays). The outside points of uniform
b have density at most M/α with respect to the displacement, where M is a Lipschitz
constant of the profile. This needs no measurability of the inverse q. The error is thus
at most Λ times the uncovered part of the outer regions, bounded in TransportCount.

transport_error_paid, transport_error_slower and transport_error_later are (4a) with separate
data on each interval. The pairing_error theorems restate it for pairingError, with one profile
and multiplier per speed, and the Almost theorems insert the numerical bound 3.6e-7.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap

/-- Measure of the unpaid parameters of one center whose outside point no speed covers. -/
def transportCenter (N : ℝ) (V : Finset ℕ) (v : ℕ) (i : ℤ) (q : ℝ → ℝ) (r : ℝ) (σ : ℤ)
    (P : ℤ → ℝ → Prop) : ℝ :=
  volume.real {b ∈ Icc (0:ℝ) 1 | ¬ P i (pairingPoint N v i (σ*(1-r*b))) ∧
    ∀ u ∈ V, ¬ ∃ m, PairingHit N u m (pairingPoint N v i (σ*(1+q b)))}

variable {N : ℝ} {V S : Finset ℕ} {v : ℕ} {F q : ℝ → ℝ} {α M r : ℝ} {σ : ℤ}
  {P : ℤ → ℝ → Prop}

theorem pairingError_eq_center (N : ℝ) (V : Finset ℕ) (v : ℕ) (q : ℝ → ℝ) (α r : ℝ) (σ : ℤ)
    (P : ℤ → ℝ → Prop) : pairingError N V v q α r σ P =
      α/(N*v) * ∑ i ∈ Finset.range v, transportCenter N V v i q r σ P := rfl

/-! ### Repeated centers -/

/-- The payment rule covers the whole interval when a slower speed has the same center. -/
def TransportPays (N : ℝ) (V : Finset ℕ) (v : ℕ) (P : ℤ → ℝ → Prop) : Prop :=
  ∀ i t, PairingHit N v i t → ∀ u ∈ V, 0 < u → u < v → (v:ℤ) ∣ u*i → P i t

/-- At a common center the interval of the slower speed contains that of the faster one. -/
private theorem transport_nested (hN : 0 < N) {u : ℕ} (hu : 0 < u) (huv : u < v) {i m : ℤ}
    (h : (u:ℤ)*i = v*m) {t : ℝ} (ht : PairingHit N v i t) :
    PairingHit N u m t ∧ pairingPoint N v i 1 < pairingPoint N u m 1 := by
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have huv' : (u:ℝ) < v := by exact_mod_cast huv
  have hv' : (0:ℝ) < v := hu'.trans huv'
  have h' : (u:ℝ)*i = v*m := by exact_mod_cast h
  constructor
  · unfold PairingHit at ht ⊢
    refine le_trans ?_ ht
    refine le_of_mul_le_mul_left ?_ hv'
    rw [← abs_of_pos hv', ← abs_mul, abs_of_pos hv',
      show (v:ℝ)*(u*t - m) = u*(v*t - i) by linear_combination h', abs_mul, abs_of_pos hu']
    exact mul_le_mul_of_nonneg_right huv'.le (abs_nonneg _)
  · have hd : 0 < 1/(2*N) := by positivity
    unfold pairingPoint
    rw [div_lt_div_iff₀ hv' hu']
    nlinarith [mul_lt_mul_of_pos_right huv' hd]

theorem transportPays_paid (hN : 0 < N) : TransportPays N V v (pairingPaid N V v) :=
  fun _ _ ht u hu hu₀ huv ⟨m,hm⟩ => ⟨u, hu, huv.ne, m, (transport_nested hN hu₀ huv hm ht).1⟩

theorem transportPays_slower (hN : 0 < N) : TransportPays N V v (pairingPaidSlower N V v) :=
  fun _ _ ht u hu hu₀ huv ⟨m,hm⟩ => ⟨u, hu, huv, m, (transport_nested hN hu₀ huv hm ht).1⟩

theorem transportPays_later (hN : 0 < N) : TransportPays N V v (pairingPaidLater N V v) :=
  fun _ _ ht u hu hu₀ huv ⟨m,hm⟩ =>
    have h := transport_nested hN hu₀ huv hm ht
    ⟨u, hu, huv.ne, m, h.1, Or.inl h.2⟩

/-- A center that is not retained has no unpaid inside point. -/
theorem transportCenter_zero (hN : 0 < N) (hV : ∀ u ∈ V, 0 < u) (hv : 0 < v)
    (hσ : σ = 1 ∨ σ = -1) (hr : 0 ≤ r) (hr' : r ≤ 2) (hP : TransportPays N V v P) {i : ℤ}
    (h : ¬ TransportRetained V v i) : transportCenter N V v i q r σ P = 0 := by
  unfold TransportRetained at h
  push Not at h
  obtain ⟨u,hu,huv,hd⟩ := h
  have e : {b ∈ Icc (0:ℝ) 1 | ¬ P i (pairingPoint N v i (σ*(1-r*b))) ∧
      ∀ u ∈ V, ¬ ∃ m, PairingHit N u m (pairingPoint N v i (σ*(1+q b)))} = ∅ := by
    refine eq_empty_of_forall_notMem fun b ⟨hb,hp,_⟩ => hp (hP i _ ?_ u hu (hV u hu) huv hd)
    have hv' : (0:ℝ) < v := by exact_mod_cast hv
    have hrb : 0 ≤ r*b := mul_nonneg hr hb.1
    have hrb' : r*b ≤ 2 := (mul_le_of_le_one_right hr hb.2).trans hr'
    have hs : |(σ:ℝ)*(1-r*b)| ≤ 1 := by
      have : |(σ:ℝ)| = 1 := by rcases hσ with rfl|rfl <;> simp
      rw [abs_mul, this, one_mul, abs_le]
      constructor <;> linarith
    rw [PairingHit, pairingPoint, mul_div_cancel₀ _ hv'.ne', add_sub_cancel_left, abs_div,
      abs_of_pos (by linarith : 0 < 2*N)]
    exact div_le_div_of_nonneg_right hs (by linarith)
  rw [transportCenter, e, measureReal_empty]

/-! ### The density of the outside points -/

/-- The displacement q b for uniform b has density at most M/α. The set A is arbitrary. -/
theorem transport_density (hα : 0 ≤ α) (hq : PairingInverse F q α)
    (hM : ∀ s t, |F s - F t| ≤ M*|s - t|) (A : Set ℝ) :
    ENNReal.ofReal α * volume {b ∈ Icc (0:ℝ) 1 | q b ∈ A} ≤
      ENNReal.ofReal M * volume (Icc 0 2 ∩ A) := by
  have hM₀ : 0 ≤ M := by simpa using (abs_nonneg _).trans (hM 1 0)
  have hL : LipschitzWith M.toNNReal F := LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hM₀]
    exact hM s t
  have h := hL.hausdorffMeasure_image_le zero_le_one (Icc 0 2 ∩ A)
  rw [hausdorffMeasure_real, ENNReal.rpow_one] at h
  refine le_trans ?_ h
  have e := Measure.addHaar_smul volume α {b ∈ Icc (0:ℝ) 1 | q b ∈ A}
  rw [Module.finrank_self, pow_one, abs_of_nonneg hα] at e
  rw [← e]
  refine measure_mono ?_
  rintro _ ⟨b,⟨hb,hA⟩,rfl⟩
  exact ⟨q b, ⟨hq.maps b hb, hA⟩, hq.eq b hb⟩

/-- One side of the outer region, on the right for σ = 1. -/
def transportSide (N : ℝ) (v : ℕ) (i σ : ℤ) : Set ℝ :=
  {t | 1/(2*N) ≤ σ*(v*t - i) ∧ σ*(v*t - i) ≤ 3/(2*N)}

private theorem transport_affine {a : ℝ} (ha : a ≠ 0) (c : ℝ) (A : Set ℝ) :
    volume ((fun s => a*s+c) ⁻¹' A) = ENNReal.ofReal |a⁻¹| * volume A := by
  rw [← measure_preimage_add_right volume c A, ← Real.volume_preimage_mul_left ha]
  rfl

/-- The displacements a in [0,2] run over one side, with scale 1/(2Nv). -/
private theorem transport_side_volume (hN : 0 < N) (hv : 0 < v) (hσ : σ = 1 ∨ σ = -1) (i : ℤ)
    (A : Set ℝ) : volume (Icc 0 2 ∩ {a : ℝ | pairingPoint N v i (σ*(1+a)) ∈ A}) =
      ENNReal.ofReal (2*N*v) * volume (A ∩ transportSide N v i σ) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hσ' : (σ:ℝ)*σ = 1 := by rcases hσ with rfl|rfl <;> simp
  have hσ₀ : (σ:ℝ) ≠ 0 := fun h => by simp [h] at hσ'
  have hc : 0 < (2*N*v)⁻¹ := by positivity
  have h := transport_affine (mul_ne_zero hσ₀ hc.ne') (pairingPoint N v i σ)
    (A ∩ transportSide N v i σ)
  have hab : |((σ:ℝ)*(2*N*v)⁻¹)⁻¹| = 2*N*v := by
    have : |(σ:ℝ)| = 1 := by rcases hσ with rfl|rfl <;> simp
    rw [abs_inv, abs_mul, this, one_mul, abs_of_pos hc, inv_inv]
  rw [hab] at h
  rw [← h]
  congr 1
  ext a
  have e : σ*(2*N*v)⁻¹*a + pairingPoint N v i σ = pairingPoint N v i (σ*(1+a)) := by
    unfold pairingPoint
    field_simp
    ring
  have e' : (σ:ℝ)*(v*pairingPoint N v i (σ*(1+a)) - i) = (1+a)/(2*N) := by
    rw [pairingPoint, mul_div_cancel₀ _ hv'.ne', add_sub_cancel_left, mul_div_assoc',
      ← mul_assoc, hσ', one_mul]
  simp only [mem_preimage, e, mem_inter_iff, mem_ofPred_eq, transportSide, e', mem_Icc]
  rw [div_le_div_iff_of_pos_right (by linarith), div_le_div_iff_of_pos_right (by linarith),
    and_comm]
  refine and_congr_right fun _ => ?_
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

private theorem transport_side_top (hN : 0 < N) (hv : 0 < v) (hσ : σ = 1 ∨ σ = -1) (i : ℤ)
    (A : Set ℝ) : volume (A ∩ transportSide N v i σ) ≠ ⊤ := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have h := transport_side_volume hN hv hσ i A
  intro ht
  rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at h
  exact ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne h

/-- The error of one center on one side, including the profile mass. -/
theorem transportCenter_le (hN : 0 < N) (hv : 0 < v) (hσ : σ = 1 ∨ σ = -1) (hα : 0 ≤ α)
    (hq : PairingInverse F q α) (hM : ∀ s t, |F s - F t| ≤ M*|s - t|) (i : ℤ) :
    α * transportCenter N V v i q r σ P ≤
      M * (2*N*v * volume.real (transportMiss N V ∩ transportSide N v i σ)) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hM₀ : 0 ≤ M := by simpa using (abs_nonneg _).trans (hM 1 0)
  have h := transport_density hα hq hM {a | pairingPoint N v i (σ*(1+a)) ∈ transportMiss N V}
  rw [transport_side_volume hN hv hσ] at h
  have h' := (mul_le_mul_right (measure_mono (μ := volume) (show
    {b ∈ Icc (0:ℝ) 1 | ¬ P i (pairingPoint N v i (σ*(1-r*b))) ∧
      ∀ u ∈ V, ¬ ∃ m, PairingHit N u m (pairingPoint N v i (σ*(1+q b)))} ⊆
    {b ∈ Icc (0:ℝ) 1 | q b ∈ {a | pairingPoint N v i (σ*(1+a)) ∈ transportMiss N V}} from
      fun b hb => ⟨hb.1, hb.2.2⟩)) (ENNReal.ofReal α)).trans h
  have hfin := transport_side_top hN hv hσ i (transportMiss N V)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)) h'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα, ENNReal.toReal_ofReal hM₀,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*N*v)] at h
  exact h

/-- At a retained center the two sides make up the outer region. -/
private theorem transport_sides (hN : 0 < N) (hv : 0 < v) {i : ℤ} (h : TransportRetained V v i) :
    volume.real (transportMiss N V ∩ transportSide N v i 1) +
      volume.real (transportMiss N V ∩ transportSide N v i (-1)) =
        volume.real (transportMiss N V ∩ transportRegion N V v i) := by
  have hd : 0 < 1/(2*N) := by positivity
  have e : transportMiss N V ∩ transportRegion N V v i =
      (transportMiss N V ∩ transportSide N v i 1) ∪
        (transportMiss N V ∩ transportSide N v i (-1)) := by
    rw [← inter_union_distrib_left]
    congr 1
    ext t
    simp only [transportRegion, transportSide, h, true_and, mem_ofPred_eq, mem_union]
    push_cast
    rcases abs_cases (v*t - i) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁]
    · constructor
      · exact fun h => Or.inl ⟨by linarith, by linarith⟩
      · rintro (h|h) <;> constructor <;> linarith
    · constructor
      · exact fun h => Or.inr ⟨by linarith, by linarith⟩
      · rintro (h|h) <;> constructor <;> linarith
  have hmeas : MeasurableSet (transportSide N v i (-1)) :=
    (measurableSet_le (f := fun _ : ℝ => 1/(2*N)) (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (g := fun _ : ℝ => 3/(2*N)) (by fun_prop) (by fun_prop))
  rw [e, measureReal_union ?_ ((transportMiss_meas N V).inter hmeas)
    (transport_side_top hN hv (Or.inl rfl) i _) (transport_side_top hN hv (Or.inr rfl) i _)]
  refine Set.disjoint_left.mpr fun t ht ht' => ?_
  have h₁ := ht.2.1
  have h₂ := ht'.2.1
  push_cast at h₁ h₂
  linarith

/-! ### (4a) with separate data on each interval -/

variable {F q : ℕ → ℕ → ℝ → ℝ} {α M c : ℕ → ℕ → ℝ} {Λ : ℝ} {P : ℕ → ℤ → ℝ → Prop}

/-- Sum the bound of one center over all primaries in S. -/
private theorem transport_collect (hN : 3 < N) (hV : ∀ u ∈ V, 0 < u) (hS : S ⊆ V)
    {T : ℕ → ℕ → ℝ} (hΛ : ∀ v ∈ S, ∀ i < v, 0 ≤ Λ)
    (h : ∀ v ∈ S, ∀ i < v,
      T v i ≤ Λ * volume.real (transportMiss N V ∩ transportRegion N V v i)) :
    ∑ v ∈ S, ∑ i ∈ Finset.range v, T v i ≤
      Λ * √(holes N V * (2*fracN N S + 9*fracN N S^2)) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  · simp [fracN]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (transportRegion_miss hN hV hS)
    (hΛ v hv 0 (hV v (hS hv))))
  simp_rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun i hi =>
    h v hv i (Finset.mem_range.mp hi)

/-- (4a) for any payment rule covering repeated centers, r = 1. -/
theorem transport_error_one (hN : 3 < N) (hV : ∀ u ∈ V, 0 < u) (hS : S ⊆ V)
    (hP : ∀ v ∈ S, TransportPays N V v (P v))
    (hα : ∀ v ∈ S, ∀ i < v, 0 ≤ α v i)
    (hq : ∀ v ∈ S, ∀ i < v, PairingInverse (F v i) (q v i) (α v i))
    (hM : ∀ v ∈ S, ∀ i < v, ∀ s t, |F v i s - F v i t| ≤ M v i * |s - t|)
    (hc : ∀ v ∈ S, ∀ i < v, 0 ≤ c v i) (hΛ : ∀ v ∈ S, ∀ i < v, c v i * 1 * M v i ≤ Λ) :
    ∑ v ∈ S, ∑ i ∈ Finset.range v, c v i * α v i/(N*v) *
      ((transportCenter N V v i (q v i) 1 1 (P v) +
        transportCenter N V v i (q v i) 1 (-1) (P v))/2) ≤
      Λ * √(holes N V * (2*fracN N S + 9*fracN N S^2)) := by
  have hN' : 0 < N := by linarith
  have hM₀ : ∀ v ∈ S, ∀ i < v, 0 ≤ M v i := fun v hv i hi => by
    simpa using (abs_nonneg _).trans (hM v hv i hi 1 0)
  have hΛ₀ : ∀ v ∈ S, ∀ i < v, 0 ≤ Λ := fun v hv i hi =>
    (mul_nonneg (mul_nonneg (hc v hv i hi) zero_le_one) (hM₀ v hv i hi)).trans (hΛ v hv i hi)
  refine transport_collect hN hV hS hΛ₀ fun v hv i hi => ?_
  have hv₀ := hV v (hS hv)
  have hv' : (0:ℝ) < v := by exact_mod_cast hv₀
  by_cases hret : TransportRetained V v i
  · have h₁ := transportCenter_le (V := V) (r := 1) (P := P v) hN' hv₀ (Or.inl rfl)
      (hα v hv i hi) (hq v hv i hi) (hM v hv i hi) i
    have h₂ := transportCenter_le (V := V) (r := 1) (P := P v) hN' hv₀ (Or.inr rfl)
      (hα v hv i hi) (hq v hv i hi) (hM v hv i hi) i
    rw [← transport_sides hN' hv₀ hret]
    set A := volume.real (transportMiss N V ∩ transportSide N v i 1)
    set B := volume.real (transportMiss N V ∩ transportSide N v i (-1))
    have hAB : 0 ≤ A + B := add_nonneg measureReal_nonneg measureReal_nonneg
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hΛ v hv i hi) hAB)
    have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
      (div_nonneg (hc v hv i hi) (by positivity : 0 ≤ 2*(N*v)))
    convert h using 1 <;> field_simp
  · rw [transportCenter_zero hN' hV hv₀ (Or.inl rfl) zero_le_one one_le_two (hP v hv) hret,
      transportCenter_zero hN' hV hv₀ (Or.inr rfl) zero_le_one one_le_two (hP v hv) hret,
      add_zero, zero_div, mul_zero]
    exact mul_nonneg (hΛ₀ v hv i hi) measureReal_nonneg

/-- (4a) for any payment rule covering repeated centers, r = 2. -/
theorem transport_error_two (hN : 3 < N) (hV : ∀ u ∈ V, 0 < u) (hS : S ⊆ V)
    (hP : ∀ v ∈ S, TransportPays N V v (P v))
    (hα : ∀ v ∈ S, ∀ i < v, 0 ≤ α v i)
    (hq : ∀ v ∈ S, ∀ i < v, PairingInverse (F v i) (q v i) (α v i))
    (hM : ∀ v ∈ S, ∀ i < v, ∀ s t, |F v i s - F v i t| ≤ M v i * |s - t|)
    (hc : ∀ v ∈ S, ∀ i < v, 0 ≤ c v i) (hΛ : ∀ v ∈ S, ∀ i < v, c v i * 2 * M v i ≤ Λ) :
    ∑ v ∈ S, ∑ i ∈ Finset.range v, c v i * α v i/(N*v) *
      transportCenter N V v i (q v i) 2 1 (P v) ≤
      Λ * √(holes N V * (2*fracN N S + 9*fracN N S^2)) := by
  have hN' : 0 < N := by linarith
  have hM₀ : ∀ v ∈ S, ∀ i < v, 0 ≤ M v i := fun v hv i hi => by
    simpa using (abs_nonneg _).trans (hM v hv i hi 1 0)
  have hΛ₀ : ∀ v ∈ S, ∀ i < v, 0 ≤ Λ := fun v hv i hi =>
    (mul_nonneg (mul_nonneg (hc v hv i hi) zero_le_two) (hM₀ v hv i hi)).trans (hΛ v hv i hi)
  refine transport_collect hN hV hS hΛ₀ fun v hv i hi => ?_
  have hv₀ := hV v (hS hv)
  have hv' : (0:ℝ) < v := by exact_mod_cast hv₀
  by_cases hret : TransportRetained V v i
  · have h₁ := transportCenter_le (V := V) (r := 2) (P := P v) hN' hv₀ (Or.inl rfl)
      (hα v hv i hi) (hq v hv i hi) (hM v hv i hi) i
    have hle : volume.real (transportMiss N V ∩ transportSide N v i 1) ≤
        volume.real (transportMiss N V ∩ transportRegion N V v i) := by
      rw [← transport_sides hN' hv₀ hret]
      exact le_add_of_nonneg_right measureReal_nonneg
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (hΛ₀ v hv i hi))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hΛ v hv i hi) measureReal_nonneg)
    have h := mul_le_mul_of_nonneg_left h₁
      (div_nonneg (hc v hv i hi) (by positivity : 0 ≤ N*v))
    convert h using 1 <;> field_simp
  · rw [transportCenter_zero hN' hV hv₀ (Or.inl rfl) zero_le_two le_rfl (hP v hv) hret, mul_zero]
    exact mul_nonneg (hΛ₀ v hv i hi) measureReal_nonneg

/-- (4a) when c_v pays, averaged over the two halves. -/
theorem transport_error_paid (hN : 3 < N) (hV : ∀ u ∈ V, 0 < u) (hS : S ⊆ V)
    (hF : ∀ v ∈ S, ∀ i < v, PairingProfile (F v i) (α v i))
    (hq : ∀ v ∈ S, ∀ i < v, PairingInverse (F v i) (q v i) (α v i))
    (hM : ∀ v ∈ S, ∀ i < v, ∀ s t, |F v i s - F v i t| ≤ M v i * |s - t|)
    (hc : ∀ v ∈ S, ∀ i < v, 0 ≤ c v i) (hΛ : ∀ v ∈ S, ∀ i < v, c v i * 1 * M v i ≤ Λ) :
    ∑ v ∈ S, ∑ i ∈ Finset.range v, c v i * α v i/(N*v) *
      ((transportCenter N V v i (q v i) 1 1 (pairingPaid N V v) +
        transportCenter N V v i (q v i) 1 (-1) (pairingPaid N V v))/2) ≤
      Λ * √(holes N V * (2*fracN N S + 9*fracN N S^2)) :=
  transport_error_one hN hV hS (fun _ _ => transportPays_paid (by linarith))
    (fun v hv i hi => (hF v hv i hi).pos.le) hq hM hc hΛ

/-- (4a) when c_v⁺ pays, averaged over the two halves. -/
theorem transport_error_slower (hN : 3 < N) (hV : ∀ u ∈ V, 0 < u) (hS : S ⊆ V)
    (hF : ∀ v ∈ S, ∀ i < v, PairingProfile (F v i) (α v i))
    (hq : ∀ v ∈ S, ∀ i < v, PairingInverse (F v i) (q v i) (α v i))
    (hM : ∀ v ∈ S, ∀ i < v, ∀ s t, |F v i s - F v i t| ≤ M v i * |s - t|)
    (hc : ∀ v ∈ S, ∀ i < v, 0 ≤ c v i) (hΛ : ∀ v ∈ S, ∀ i < v, c v i * 1 * M v i ≤ Λ) :
    ∑ v ∈ S, ∑ i ∈ Finset.range v, c v i * α v i/(N*v) *
      ((transportCenter N V v i (q v i) 1 1 (pairingPaidSlower N V v) +
        transportCenter N V v i (q v i) 1 (-1) (pairingPaidSlower N V v))/2) ≤
      Λ * √(holes N V * (2*fracN N S + 9*fracN N S^2)) :=
  transport_error_one hN hV hS (fun _ _ => transportPays_slower (by linarith))
    (fun v hv i hi => (hF v hv i hi).pos.le) hq hM hc hΛ

/-- (4a) when c_v^→ pays, with r = 2 and the outside point on the right. -/
theorem transport_error_later (hN : 3 < N) (hV : ∀ u ∈ V, 0 < u) (hS : S ⊆ V)
    (hF : ∀ v ∈ S, ∀ i < v, PairingProfile (F v i) (α v i))
    (hq : ∀ v ∈ S, ∀ i < v, PairingInverse (F v i) (q v i) (α v i))
    (hM : ∀ v ∈ S, ∀ i < v, ∀ s t, |F v i s - F v i t| ≤ M v i * |s - t|)
    (hc : ∀ v ∈ S, ∀ i < v, 0 ≤ c v i) (hΛ : ∀ v ∈ S, ∀ i < v, c v i * 2 * M v i ≤ Λ) :
    ∑ v ∈ S, ∑ i ∈ Finset.range v, c v i * α v i/(N*v) *
      transportCenter N V v i (q v i) 2 1 (pairingPaidLater N V v) ≤
      Λ * √(holes N V * (2*fracN N S + 9*fracN N S^2)) :=
  transport_error_two hN hV hS (fun _ _ => transportPays_later (by linarith))
    (fun v hv i hi => (hF v hv i hi).pos.le) hq hM hc hΛ

/-! ### One profile and multiplier per speed -/

section PerSpeed
variable {F q : ℕ → ℝ → ℝ} {α M c : ℕ → ℝ}

/-- (4a) for pairingError with r = 1 and any payment rule covering repeated centers. -/
theorem pairing_error_one (hN : 3 < N) (hV : ∀ u ∈ V, 0 < u) (hS : S ⊆ V)
    (hP : ∀ v ∈ S, TransportPays N V v (P v)) (hF : ∀ v ∈ S, PairingProfile (F v) (α v))
    (hq : ∀ v ∈ S, PairingInverse (F v) (q v) (α v))
    (hM : ∀ v ∈ S, ∀ s t, |F v s - F v t| ≤ M v * |s - t|)
    (hc : ∀ v ∈ S, 0 ≤ c v) (hΛ : ∀ v ∈ S, c v * 1 * M v ≤ Λ) :
    ∑ v ∈ S, c v * ((pairingError N V v (q v) (α v) 1 1 (P v) +
      pairingError N V v (q v) (α v) 1 (-1) (P v))/2) ≤
      Λ * √(holes N V * (2*fracN N S + 9*fracN N S^2)) := by
  refine (Finset.sum_congr rfl fun v _ => ?_).trans_le (transport_error_one hN hV hS hP
    (F := fun v _ => F v) (q := fun v _ => q v) (α := fun v _ => α v) (M := fun v _ => M v)
    (c := fun v _ => c v) (fun v hv _ _ => (hF v hv).pos.le) (fun v hv _ _ => hq v hv)
    (fun v hv _ _ => hM v hv) (fun v hv _ _ => hc v hv) (fun v hv _ _ => hΛ v hv))
  rw [pairingError_eq_center, pairingError_eq_center, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_add_distrib]
  ring

/-- (4a) for pairingError with r = 2. -/
theorem pairing_error_two (hN : 3 < N) (hV : ∀ u ∈ V, 0 < u) (hS : S ⊆ V)
    (hP : ∀ v ∈ S, TransportPays N V v (P v)) (hF : ∀ v ∈ S, PairingProfile (F v) (α v))
    (hq : ∀ v ∈ S, PairingInverse (F v) (q v) (α v))
    (hM : ∀ v ∈ S, ∀ s t, |F v s - F v t| ≤ M v * |s - t|)
    (hc : ∀ v ∈ S, 0 ≤ c v) (hΛ : ∀ v ∈ S, c v * 2 * M v ≤ Λ) :
    ∑ v ∈ S, c v * pairingError N V v (q v) (α v) 2 1 (P v) ≤
      Λ * √(holes N V * (2*fracN N S + 9*fracN N S^2)) := by
  refine (Finset.sum_congr rfl fun v _ => ?_).trans_le (transport_error_two hN hV hS hP
    (F := fun v _ => F v) (q := fun v _ => q v) (α := fun v _ => α v) (M := fun v _ => M v)
    (c := fun v _ => c v) (fun v hv _ _ => (hF v hv).pos.le) (fun v hv _ _ => hq v hv)
    (fun v hv _ _ => hM v hv) (fun v hv _ _ => hc v hv) (fun v hv _ _ => hΛ v hv))
  rw [pairingError_eq_center, ← Finset.mul_sum]
  ring

end PerSpeed

/-! ### The numerical bound for an almost cover -/

/-- The second inequality of (4a), from δ ≤ 1e-14 and a ≤ 1.055. -/
theorem Almost.transport_const (H : Almost N V) (hS : S ⊆ V) (hΛ : 0 ≤ Λ) :
    Λ * √(holes N V * (2*fracN N S + 9*fracN N S^2)) ≤ 3.6e-7 * Λ := by
  have ha : 0 ≤ fracN N S := div_nonneg (Nat.cast_nonneg _) H.nz.le
  have ha' : fracN N S ≤ 1.055 := by
    rw [← H.mass]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS) H.nz.le
  have h : holes N V * (2*fracN N S + 9*fracN N S^2) ≤ 0.00000000000001 * 12.2 :=
    mul_le_mul H.loss (by nlinarith) (by positivity) (by norm_num)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, h.trans ?_⟩) hΛ
  norm_num

/-- With Λ ≤ 9 the error and 30δ fit in the common allowance Δ = 0.000005. -/
theorem Almost.transport_allowance (H : Almost N V) (hΛ : Λ ≤ 9) :
    3.6e-7 * Λ + 30 * holes N V ≤ 0.000005 := by
  have := H.loss
  norm_num at this ⊢
  linarith

/-- (4a) with its numerical bound when c_v pays, per-interval data. -/
theorem Almost.transport_error_paid (H : Almost N V) (hS : S ⊆ V) (hΛ₀ : 0 ≤ Λ)
    (hF : ∀ v ∈ S, ∀ i < v, PairingProfile (F v i) (α v i))
    (hq : ∀ v ∈ S, ∀ i < v, PairingInverse (F v i) (q v i) (α v i))
    (hM : ∀ v ∈ S, ∀ i < v, ∀ s t, |F v i s - F v i t| ≤ M v i * |s - t|)
    (hc : ∀ v ∈ S, ∀ i < v, 0 ≤ c v i) (hΛ : ∀ v ∈ S, ∀ i < v, c v i * 1 * M v i ≤ Λ) :
    ∑ v ∈ S, ∑ i ∈ Finset.range v, c v i * α v i/(N*v) *
      ((transportCenter N V v i (q v i) 1 1 (pairingPaid N V v) +
        transportCenter N V v i (q v i) 1 (-1) (pairingPaid N V v))/2) ≤ 3.6e-7 * Λ :=
  (Gain55.transport_error_paid (by linarith [H.large]) H.pos hS hF hq hM hc hΛ).trans
    (H.transport_const hS hΛ₀)

/-- (4a) with its numerical bound when c_v⁺ pays, per-interval data. -/
theorem Almost.transport_error_slower (H : Almost N V) (hS : S ⊆ V) (hΛ₀ : 0 ≤ Λ)
    (hF : ∀ v ∈ S, ∀ i < v, PairingProfile (F v i) (α v i))
    (hq : ∀ v ∈ S, ∀ i < v, PairingInverse (F v i) (q v i) (α v i))
    (hM : ∀ v ∈ S, ∀ i < v, ∀ s t, |F v i s - F v i t| ≤ M v i * |s - t|)
    (hc : ∀ v ∈ S, ∀ i < v, 0 ≤ c v i) (hΛ : ∀ v ∈ S, ∀ i < v, c v i * 1 * M v i ≤ Λ) :
    ∑ v ∈ S, ∑ i ∈ Finset.range v, c v i * α v i/(N*v) *
      ((transportCenter N V v i (q v i) 1 1 (pairingPaidSlower N V v) +
        transportCenter N V v i (q v i) 1 (-1) (pairingPaidSlower N V v))/2) ≤ 3.6e-7 * Λ :=
  (Gain55.transport_error_slower (by linarith [H.large]) H.pos hS hF hq hM hc hΛ).trans
    (H.transport_const hS hΛ₀)

/-- (4a) with its numerical bound when c_v^→ pays, per-interval data. -/
theorem Almost.transport_error_later (H : Almost N V) (hS : S ⊆ V) (hΛ₀ : 0 ≤ Λ)
    (hF : ∀ v ∈ S, ∀ i < v, PairingProfile (F v i) (α v i))
    (hq : ∀ v ∈ S, ∀ i < v, PairingInverse (F v i) (q v i) (α v i))
    (hM : ∀ v ∈ S, ∀ i < v, ∀ s t, |F v i s - F v i t| ≤ M v i * |s - t|)
    (hc : ∀ v ∈ S, ∀ i < v, 0 ≤ c v i) (hΛ : ∀ v ∈ S, ∀ i < v, c v i * 2 * M v i ≤ Λ) :
    ∑ v ∈ S, ∑ i ∈ Finset.range v, c v i * α v i/(N*v) *
      transportCenter N V v i (q v i) 2 1 (pairingPaidLater N V v) ≤ 3.6e-7 * Λ :=
  (Gain55.transport_error_later (by linarith [H.large]) H.pos hS hF hq hM hc hΛ).trans
    (H.transport_const hS hΛ₀)

/-! ### A single profile -/

section Uniform
variable {F : ℝ → ℝ} {α L : ℝ}

private theorem transport_slope_nonneg (hL : ∀ s t, |F s - F t| ≤ L*|s - t|) : 0 ≤ L := by
  simpa using (abs_nonneg _).trans (hL 1 0)

/-- The errors of interval_pairing over S. Take Λ = L, or Λ = 9 when L ≤ 9. -/
theorem Almost.pairing_error_paid (H : Almost N V) (hS : S ⊆ V) (hF : PairingProfile F α)
    (hL : ∀ s t, |F s - F t| ≤ L*|s - t|) (hΛ : L ≤ Λ) :
    ∑ v ∈ S, (pairingError N V v (pairingInv F α) α 1 1 (pairingPaid N V v) +
      pairingError N V v (pairingInv F α) α 1 (-1) (pairingPaid N V v))/2 ≤ 3.6e-7 * Λ := by
  have h := pairing_error_one (c := fun _ => 1) (F := fun _ => F) (Λ := Λ)
    (by linarith [H.large]) H.pos hS (fun _ _ => transportPays_paid H.nz) (fun _ _ => hF)
    (fun _ _ => hF.inverse) (fun _ _ => hL) (fun _ _ => zero_le_one)
    (fun _ _ => by rwa [one_mul, one_mul])
  simp only [one_mul] at h
  exact h.trans (H.transport_const hS ((transport_slope_nonneg hL).trans hΛ))

/-- The errors of interval_pairing_slower over S. -/
theorem Almost.pairing_error_slower (H : Almost N V) (hS : S ⊆ V) (hF : PairingProfile F α)
    (hL : ∀ s t, |F s - F t| ≤ L*|s - t|) (hΛ : L ≤ Λ) :
    ∑ v ∈ S, (pairingError N V v (pairingInv F α) α 1 1 (pairingPaidSlower N V v) +
      pairingError N V v (pairingInv F α) α 1 (-1) (pairingPaidSlower N V v))/2 ≤
        3.6e-7 * Λ := by
  have h := pairing_error_one (c := fun _ => 1) (F := fun _ => F) (Λ := Λ)
    (by linarith [H.large]) H.pos hS (fun _ _ => transportPays_slower H.nz) (fun _ _ => hF)
    (fun _ _ => hF.inverse) (fun _ _ => hL) (fun _ _ => zero_le_one)
    (fun _ _ => by rwa [one_mul, one_mul])
  simp only [one_mul] at h
  exact h.trans (H.transport_const hS ((transport_slope_nonneg hL).trans hΛ))

/-- The errors of interval_pairing_later over S. Here r = 2, so Λ must be at least 2L. -/
theorem Almost.pairing_error_later (H : Almost N V) (hS : S ⊆ V) (hF : PairingProfile F α)
    (hL : ∀ s t, |F s - F t| ≤ L*|s - t|) (hΛ : 2*L ≤ Λ) :
    ∑ v ∈ S, pairingError N V v (pairingInv F α) α 2 1 (pairingPaidLater N V v) ≤
      3.6e-7 * Λ := by
  have h := pairing_error_two (c := fun _ => 1) (F := fun _ => F) (Λ := Λ)
    (by linarith [H.large]) H.pos hS (fun _ _ => transportPays_later H.nz) (fun _ _ => hF)
    (fun _ _ => hF.inverse) (fun _ _ => hL) (fun _ _ => zero_le_one)
    (fun _ _ => by rwa [one_mul])
  simp only [one_mul] at h
  exact h.trans (H.transport_const hS (by linarith [transport_slope_nonneg hL]))

end Uniform

end LonelyRunner.Gain55
