module

public import Gain55.TransportGrid
public import Gain55.Setup
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-!
The count Y of outer regions in the proof of (4a), §3. A center i/v of speed v is retained
when no slower speed of V has a center there. Its outer region is the set of points at
distances between d/v and 3d/v, with d = 1/(2N). For a set S of primaries of mass a we prove
∫Y² ≤ 2a + 9a² and, by Cauchy–Schwarz on the uncovered set, ∫ over it of Y ≤ √(δ(2a+9a²)).
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap

/-- The points hit by no speed of V, on the line. -/
def transportMiss (N : ℝ) (V : Finset ℕ) : Set ℝ := {t | ∀ u ∈ V, ¬ ∃ m, PairingHit N u m t}

/-- No slower speed of V has a center at i/v. -/
def TransportRetained (V : Finset ℕ) (v : ℕ) (i : ℤ) : Prop :=
  ∀ u ∈ V, u < v → ¬ (v:ℤ) ∣ u*i

/-- The outer region of a retained center, both sides. It is empty at the other centers. -/
def transportRegion (N : ℝ) (V : Finset ℕ) (v : ℕ) (i : ℤ) : Set ℝ :=
  {t | TransportRetained V v i ∧ 1/(2*N) ≤ |v*t - i| ∧ |v*t - i| ≤ 3/(2*N)}

/-- The count Y, with all lifts. -/
def transportCount (N : ℝ) (V S : Finset ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑ w ∈ S, ∑' m, (transportRegion N V w m).indicator 1 t

variable {N : ℝ} {V S : Finset ℕ} {v w : ℕ}

private theorem transport_indicator {A B : Set ℝ} {s t : ℝ} (h : s ∈ A ↔ t ∈ B) :
    A.indicator (1 : ℝ → ℝ≥0∞) s = B.indicator 1 t := by
  by_cases ht : t ∈ B
  · rw [indicator_of_mem ht, indicator_of_mem (h.mpr ht)]; rfl
  · rw [indicator_of_notMem ht, indicator_of_notMem (mt h.mp ht)]

theorem transportRegion_meas (N : ℝ) (V : Finset ℕ) (v : ℕ) (i : ℤ) :
    MeasurableSet (transportRegion N V v i) := by
  change MeasurableSet ({_t : ℝ | TransportRetained V v i} ∩
    ({t : ℝ | 1/(2*N) ≤ |v*t - i|} ∩ {t : ℝ | |v*t - i| ≤ 3/(2*N)}))
  refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le (f := fun _ : ℝ => 1/(2*N)) (g := fun t => |v*t - i|)
      (by fun_prop) (by fun_prop)
  · exact measurableSet_le (f := fun t : ℝ => |v*t - i|) (g := fun _ => 3/(2*N))
      (by fun_prop) (by fun_prop)

theorem transportRegion_shift (N : ℝ) (V : Finset ℕ) (v : ℕ) (i : ℤ) (t : ℝ) :
    t+1 ∈ transportRegion N V v (i+v) ↔ t ∈ transportRegion N V v i := by
  have h : TransportRetained V v (i+v) ↔ TransportRetained V v i := by
    refine forall₃_congr fun u _ _ => not_congr ?_
    rw [mul_add, dvd_add_left (dvd_mul_left _ _)]
  simp only [transportRegion, mem_ofPred_eq, h]
  push_cast
  rw [show (v:ℝ)*(t+1) - (i+v) = v*t - i by ring]

theorem transportMiss_meas (N : ℝ) (V : Finset ℕ) : MeasurableSet (transportMiss N V) := by
  have e : transportMiss N V = (⋃ u ∈ V, ⋃ m, {t | PairingHit N u m t})ᶜ := by
    ext t; simp [transportMiss]
  rw [e]
  exact (Finset.measurableSet_biUnion _ fun u _ => .iUnion fun m =>
    PairingHit.measurableSet N u m).compl

theorem transportMiss_shift (N : ℝ) (V : Finset ℕ) (t : ℝ) :
    t+1 ∈ transportMiss N V ↔ t ∈ transportMiss N V := by
  refine forall₂_congr fun u _ => not_congr ?_
  rw [← (Equiv.addRight (u:ℤ)).exists_congr_right]
  exact exists_congr fun m => PairingHit.shift

/-- The uncovered measure in one period is δ. -/
theorem transportMiss_volume (N : ℝ) (V : Finset ℕ) :
    volume (transportMiss N V ∩ Ioc 0 1) = ENNReal.ofReal (holes N V) := by
  have hfin : volume (uncovered V (rad N)) ≠ ⊤ :=
    (measure_ne_top_of_subset (s := Icc (0 : ℝ) 1) (fun _ h => h.1) measure_Icc_lt_top.ne)
  rw [holes, ofReal_measureReal hfin]
  apply measure_congr
  filter_upwards [Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := 1)] with t ht
  have e : t ∈ transportMiss N V ↔ ∀ u ∈ V, rad N < distZ (u*t) := by
    refine forall₂_congr fun u _ => ?_
    rw [pairing_hit_iff_round, not_le]
    rfl
  simp only [uncovered, mem_inter_iff, mem_ofPred_eq, e, ht]
  exact and_comm

theorem transportCount_meas (N : ℝ) (V S : Finset ℕ) : Measurable (transportCount N V S) :=
  Finset.measurable_fun_sum _ fun w _ => .tsum fun m =>
    measurable_one.indicator (transportRegion_meas N V w m)

theorem transportCount_shift (N : ℝ) (V S : Finset ℕ) (t : ℝ) :
    transportCount N V S (t+1) = transportCount N V S t := by
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← (Equiv.addRight (w:ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  exact transport_indicator (transportRegion_shift N V w m t)

/-- Integrate a periodic function against Y. -/
theorem transportCount_integral (hS : ∀ v ∈ S, 0 < v) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hper : ∀ t, g (t+1) = g t) :
    ∫⁻ t in Ioc (0:ℝ) 1, transportCount N V S t * g t =
      ∑ v ∈ S, ∑ i ∈ Finset.range v, ∫⁻ t in transportRegion N V v i, g t := by
  have hm (w : ℕ) (m : ℤ) : Measurable fun t =>
      (transportRegion N V w m).indicator (1 : ℝ → ℝ≥0∞) t * g t :=
    (measurable_one.indicator (transportRegion_meas N V w m)).mul hg
  have e (t : ℝ) : transportCount N V S t * g t =
      ∑ w ∈ S, ∑' m, (transportRegion N V w m).indicator (1 : ℝ → ℝ≥0∞) t * g t := by
    rw [transportCount, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => ENNReal.tsum_mul_right.symm
  simp_rw [e]
  rw [lintegral_finsetSum _ fun w _ => .tsum (hm w)]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [transport_unfold (hS v hv) _ (hm v) fun m t => by
    simp only [hper, transport_indicator (transportRegion_shift N V v m t)]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lintegral_indicator (transportRegion_meas N V v i)]
  refine lintegral_congr fun t => ?_
  by_cases h : t ∈ transportRegion N V v i <;> simp [h]

/-! ### The second moment -/

theorem transportRegion_outer (N : ℝ) (V : Finset ℕ) (v : ℕ) (i : ℤ) :
    transportRegion N V v i ⊆ transportOuter N v i := fun _ h => h.2.2

/-- The two sides of one center have total length at most 4d/v. -/
theorem transportRegion_volume (hN : 0 < N) (hv : 0 < v) (i : ℤ) :
    volume (transportRegion N V v i) ≤ ENNReal.ofReal (2/(N*v)) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hsub : transportRegion N V v i ⊆
      Icc ((i - 3/(2*N))/v) ((i - 1/(2*N))/v) ∪ Icc ((i + 1/(2*N))/v) ((i + 3/(2*N))/v) := by
    rintro t ⟨-,h₁,h₂⟩
    simp only [mem_union, mem_Icc, div_le_iff₀ hv', le_div_iff₀ hv']
    obtain ⟨h₃,h₄⟩ := abs_le.mp h₂
    rcases le_abs.mp h₁ with h|h
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq ?_
  have e₁ : (i - 1/(2*N))/v - (i - 3/(2*N))/v = 1/(N*v) := by field_simp; ring
  have e₂ : (i + 3/(2*N))/v - (i + 1/(2*N))/v = 1/(N*v) := by field_simp; ring
  rw [Real.volume_Icc, Real.volume_Icc, e₁, e₂, ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  congr 1
  ring

/-- Different centers of the same speed have disjoint regions. -/
theorem transportRegion_same (hN : 3 < N) {i m : ℤ} (h : m ≠ i) :
    transportRegion N V v m ∩ transportRegion N V v i = ∅ := by
  refine eq_empty_of_forall_notMem fun t ⟨h₁,h₂⟩ => h ?_
  have hd : 3/(2*N) < 1/2 := by
    rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith
  have h₃ := abs_le.mp h₁.2.2
  have h₄ := abs_le.mp h₂.2.2
  have h₅ : (m:ℝ) < i + 1 := by linarith
  have h₆ : (i:ℝ) < m + 1 := by linarith
  norm_cast at h₅ h₆
  omega

/-- Retained centers of two different speeds are distinct. -/
theorem transportRegion_distinct (hvV : v ∈ V) (hwV : w ∈ V) (hne : w ≠ v)
    {i m : ℤ} (h : pairingIndex v w i m = 0) :
    transportRegion N V w m ∩ transportRegion N V v i = ∅ := by
  have e : (m:ℤ)*v = i*w := by
    have h₁ : ((v/v.gcd w : ℕ):ℤ) * (v.gcd w : ℕ) = v := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left v w)
    have h₂ : ((w/v.gcd w : ℕ):ℤ) * (v.gcd w : ℕ) = w := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right v w)
    unfold pairingIndex at h
    linear_combination ((v.gcd w : ℕ):ℤ) * h - m*h₁ + i*h₂
  refine eq_empty_of_forall_notMem fun t ⟨h₁,h₂⟩ => ?_
  rcases lt_or_gt_of_ne hne with h|h
  · exact h₂.1 w hwV h ⟨m, by linarith⟩
  · exact h₁.1 v hvV h ⟨i, by linarith⟩

/-- ∫Y² ≤ 2a + 9a². -/
theorem transportCount_sq (hN : 3 < N) (hV : ∀ u ∈ V, 0 < u) (hS : S ⊆ V) :
    ∫⁻ t in Ioc (0:ℝ) 1, transportCount N V S t * transportCount N V S t ≤
      ENNReal.ofReal (2*fracN N S + 9*fracN N S^2) := by
  have hN' : 0 < N := by linarith
  rw [transportCount_integral (fun v hv => hV v (hS hv)) (transportCount_meas N V S)
    (transportCount_shift N V S)]
  have hexp (v : ℕ) (i : ℤ) : ∫⁻ t in transportRegion N V v i, transportCount N V S t =
      ∑ w ∈ S, ∑' m, volume (transportRegion N V w m ∩ transportRegion N V v i) := by
    unfold transportCount
    rw [lintegral_finsetSum _ fun w _ => .tsum fun m =>
      measurable_one.indicator (transportRegion_meas N V w m)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [lintegral_tsum fun m =>
      (measurable_one.indicator (transportRegion_meas N V w m)).aemeasurable]
    refine tsum_congr fun m => ?_
    rw [lintegral_indicator_one (transportRegion_meas N V w m),
      Measure.restrict_apply (transportRegion_meas N V w m)]
  simp_rw [hexp]
  have hrow : ∀ v ∈ S, ∑ i ∈ Finset.range v, ∑ w ∈ S,
      ∑' m, volume (transportRegion N V w m ∩ transportRegion N V v i) ≤
        ENNReal.ofReal (2/N) + S.card * ENNReal.ofReal (9/N^2) := by
    intro v hv
    have hv₀ := hV v (hS hv)
    have hv' : (0:ℝ) < v := by exact_mod_cast hv₀
    rw [Finset.sum_comm, ← Finset.add_sum_erase S _ hv]
    refine add_le_add ?_ ?_
    · have h (i : ℕ) : ∑' m, volume (transportRegion N V v m ∩ transportRegion N V v i) ≤
          ENNReal.ofReal (2/(N*v)) := by
        rw [tsum_eq_single (i:ℤ) fun m hm => by rw [transportRegion_same hN hm, measure_empty],
          inter_self]
        exact transportRegion_volume hN' hv₀ i
      refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul hv'.le]
      congr 1
      field_simp
    · have h (w) (hw : w ∈ S.erase v) : ∑ i ∈ Finset.range v,
          ∑' m, volume (transportRegion N V w m ∩ transportRegion N V v i) ≤
            ENNReal.ofReal (9/N^2) := by
        obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hw
        refine (Finset.sum_le_sum fun i _ => tsum_le_tsum fun m => ?_).trans
          (transport_pair hN' hv₀ (hV w (hS hw)))
        split_ifs with h
        · rw [transportRegion_distinct (hS hv) (hS hw) hne h, measure_empty]
        · rw [inter_comm]
          exact measure_mono (inter_subset_inter (transportRegion_outer N V v i)
            (transportRegion_outer N V w m))
      refine (Finset.sum_le_sum h).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact Finset.erase_subset v S
  refine (Finset.sum_le_sum hrow).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  unfold fracN
  ring

/-- The uncovered part of the outer regions, by Cauchy–Schwarz. -/
theorem transportRegion_miss (hN : 3 < N) (hV : ∀ u ∈ V, 0 < u) (hS : S ⊆ V) :
    ∑ v ∈ S, ∑ i ∈ Finset.range v,
      volume.real (transportMiss N V ∩ transportRegion N V v i) ≤
        √(holes N V * (2*fracN N S + 9*fracN N S^2)) := by
  have hN' : 0 < N := by linarith
  have hδ : 0 ≤ holes N V := measureReal_nonneg
  have ha : 0 ≤ fracN N S := div_nonneg (Nat.cast_nonneg _) hN'.le
  have hM := transportMiss_meas N V
  have hI : Measurable ((transportMiss N V).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator hM
  have h₁ := transportCount_integral (N := N) (V := V) (fun v hv => hV v (hS hv)) hI fun t =>
    transport_indicator (transportMiss_shift N V t)
  have h₂ := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0:ℝ) 1))
    Real.HolderConjugate.two_two (transportCount_meas N V S).aemeasurable hI.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two, sq] at h₂
  have h₃ : ∫⁻ t in Ioc (0:ℝ) 1, (transportMiss N V).indicator (1 : ℝ → ℝ≥0∞) t *
      (transportMiss N V).indicator 1 t = ENNReal.ofReal (holes N V) := by
    rw [← transportMiss_volume, ← Measure.restrict_apply hM, ← lintegral_indicator_one hM]
    refine lintegral_congr fun t => ?_
    by_cases h : t ∈ transportMiss N V <;> simp [h]
  rw [h₁, h₃] at h₂
  have h₄ : ∑ v ∈ S, ∑ i ∈ Finset.range v, volume (transportMiss N V ∩ transportRegion N V v i) ≤
      ENNReal.ofReal √(holes N V * (2*fracN N S + 9*fracN N S^2)) := by
    simp_rw [lintegral_indicator_one hM, Measure.restrict_apply hM] at h₂
    refine h₂.trans ((mul_le_mul_left (ENNReal.rpow_le_rpow
      (transportCount_sq hN hV hS) (by norm_num)) _).trans_eq ?_)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow, mul_comm]
  have hfin (v) (hv : v ∈ S) (i : ℕ) :
      volume (transportMiss N V ∩ transportRegion N V v i) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt
      ((transportRegion_volume hN' (hV v (hS hv)) i).trans_lt ENNReal.ofReal_lt_top)).ne
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)]
  refine le_trans (le_of_eq ?_) h₄
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
  exact Finset.sum_congr rfl fun i _ => ofReal_measureReal (hfin v hv i)

end LonelyRunner.Gain55
