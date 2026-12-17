module

public import Mathlib.Algebra.Order.Interval.Set.Group
public import Gain55.PairingGeometry
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
Two measure facts used for (4a) of §3. The first unfolds a periodic sum of functions on
one period. The second is the count behind the bound 9/N²: for two speeds, the overlaps
of intervals with distinct centers are controlled by the integral of the overlap length,
since the differences of centers lie on the 1/lcm grid and zero is absent.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace LonelyRunner.Gain55

/-! ### Unfolding one period -/

/-- Sum over all lifts on one period = sum over one set of residues on the line. -/
theorem transport_unfold {w : ℕ} (hw : 0 < w) (k : ℤ → ℝ → ℝ≥0∞) (hk : ∀ m, Measurable (k m))
    (hper : ∀ m t, k (m+w) (t+1) = k m t) :
    ∫⁻ t in Ioc (0:ℝ) 1, ∑' m, k m t = ∑ i ∈ Finset.range w, ∫⁻ t, k i t := by
  have : NeZero w := ⟨hw.ne'⟩
  have hper' (l : ℤ) : ∀ m t, k (m+l*w) (t+l) = k m t := by
    induction l using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro m t
      rw [← ih m t, ← hper (m+(n:ℤ)*w) (t+((n:ℤ):ℝ))]
      push_cast
      ring_nf
    | pred n ih =>
      intro m t
      rw [← ih m t, ← hper (m+(-(n:ℤ)-1)*w) (t+((-(n:ℤ)-1:ℤ):ℝ))]
      push_cast
      ring_nf
  rw [lintegral_tsum fun m => (hk m).aemeasurable, ← (Int.divModEquiv w).symm.tsum_eq,
    tsum_prod (f := fun l i => ∫⁻ t in Ioc (0:ℝ) 1, k ((Int.divModEquiv w).symm (l,i)) t),
    tsum_comm, tsum_fintype,
    Finset.sum_range fun i => ∫⁻ t, k i t]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs (l : ℤ) : ∫⁻ t in Ioc (0:ℝ) 1, k ((Int.divModEquiv w).symm (l,i)) t =
      ∫⁻ t in Ioc (((-l:ℤ):ℝ)) ((-l:ℤ)+1), k i t := by
    have e : (Int.divModEquiv w).symm (l,i) = (i:ℤ) + l*w := by
      simp [Int.divModEquiv, add_comm]
    have hmp := measurePreserving_add_right (volume : Measure ℝ) ((-l:ℤ):ℝ)
    rw [e, ← hmp.setLIntegral_comp_preimage measurableSet_Ioc (hk i)]
    have hset : (fun t : ℝ => t + ((-l:ℤ):ℝ)) ⁻¹' Ioc (((-l:ℤ):ℝ)) ((-l:ℤ)+1) = Ioc 0 1 := by
      ext t
      simp only [mem_preimage, mem_Ioc]
      constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
    rw [hset]
    refine lintegral_congr fun t => ?_
    rw [← hper' l i (t + ((-l:ℤ):ℝ))]
    push_cast
    ring_nf
  simp_rw [hs]
  refine ((Equiv.neg ℤ).tsum_eq fun l : ℤ => ∫⁻ t in Ioc (l:ℝ) (l+1), k i t).trans ?_
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_intCast ℝ),
    iUnion_Ioc_intCast, Measure.restrict_univ]

/-! ### The overlap of two intervals -/

/-- Overlap length of intervals of radii A and B at center distance z. -/
def transportOverlap (A B z : ℝ) : ℝ≥0∞ := volume (Icc (-A) A ∩ Icc (z-B) (z+B))

theorem transportOverlap_eq (A B z : ℝ) :
    transportOverlap A B z = ENNReal.ofReal (min (min (2*A) (2*B)) (A+B-|z|)) := by
  rw [transportOverlap, Icc_inter_Icc, Real.volume_Icc]
  congr 1
  rcases abs_cases z with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h] <;>
  · simp only [min_def, max_def]
    split_ifs <;> linarith

theorem transportOverlap_neg (A B z : ℝ) : transportOverlap A B (-z) = transportOverlap A B z := by
  rw [transportOverlap_eq, transportOverlap_eq, abs_neg]

theorem transportOverlap_anti {A B y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) :
    transportOverlap A B z ≤ transportOverlap A B y := by
  rw [transportOverlap_eq, transportOverlap_eq, abs_of_nonneg hy, abs_of_nonneg (hy.trans h)]
  exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by linarith))

theorem transportOverlap_measurable (A B : ℝ) : Measurable (transportOverlap A B) := by
  rw [funext (transportOverlap_eq A B)]
  fun_prop

/-- The integral of the overlap is the product of the two lengths. -/
theorem transportOverlap_integral (A B : ℝ) :
    ∫⁻ z, transportOverlap A B z = ENNReal.ofReal (2*A) * ENNReal.ofReal (2*B) := by
  let f : ℝ → ℝ → ℝ≥0∞ := fun z t =>
    (Icc (-A) A).indicator 1 t * (Icc (-B) B).indicator 1 (t-z)
  have hf : Measurable (Function.uncurry f) :=
    ((measurable_one.indicator measurableSet_Icc).comp measurable_snd).mul
      ((measurable_one.indicator measurableSet_Icc).comp (measurable_snd.sub measurable_fst))
  have h₁ (z : ℝ) : transportOverlap A B z = ∫⁻ t, f z t := by
    rw [transportOverlap, ← lintegral_indicator_one (measurableSet_Icc.inter measurableSet_Icc)]
    refine lintegral_congr fun t => ?_
    have e : t-z ∈ Icc (-B) B ↔ t ∈ Icc (z-B) (z+B) := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
    simp only [f, indicator_apply, mem_inter_iff, e, Pi.one_apply]
    by_cases h : t ∈ Icc (-A) A <;> simp [h]
  simp_rw [h₁]
  rw [lintegral_lintegral_swap hf.aemeasurable]
  have h₂ (t : ℝ) : ∫⁻ z, f z t = ENNReal.ofReal (2*B) * (Icc (-A) A).indicator 1 t := by
    simp only [f]
    rw [lintegral_const_mul _ (by
      exact (measurable_one.indicator measurableSet_Icc).comp (measurable_const.sub measurable_id)),
      mul_comm]
    congr 1
    rw [lintegral_sub_left_eq_self (fun z => (Icc (-B) B).indicator (1 : ℝ → ℝ≥0∞) z) t,
      lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    congr 1
    ring
  simp_rw [h₂]
  rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Icc),
    lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, mul_comm]
  congr 2
  ring

/-! ### Nonzero points of a grid -/

/-- For an even function nonincreasing on the positive ray, the nonzero grid points cost
at most the integral. -/
theorem transport_grid {h : ℝ → ℝ≥0∞} (hm : Measurable h) (he : ∀ z, h (-z) = h z)
    (ha : ∀ y z, 0 ≤ y → y ≤ z → h z ≤ h y) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c * ∑' j : ℤ, (if j = 0 then 0 else h (c*j)) ≤ ∫⁻ z, h z := by
  have hhalf : ENNReal.ofReal c * ∑' k : ℕ, h (c*((k:ℝ)+1)) ≤ ∫⁻ z in Ioi 0, h z := by
    have hs (k : ℕ) : ENNReal.ofReal c * h (c*((k:ℝ)+1)) ≤
        ∫⁻ z in Ioc (c*(k:ℝ)) (c*((k:ℝ)+1)), h z := by
      have hv : volume (Ioc (c*(k:ℝ)) (c*((k:ℝ)+1))) = ENNReal.ofReal c := by
        rw [Real.volume_Ioc]; congr 1; ring
      rw [← hv, mul_comm, ← setLIntegral_const]
      refine setLIntegral_mono hm fun z hz => ha _ _ ?_ hz.2
      exact (mul_nonneg hc.le (Nat.cast_nonneg k)).trans hz.1.le
    have hd : Pairwise (Function.onFun Disjoint fun k : ℕ =>
        Ioc (c*(k:ℝ)) (c*((k:ℝ)+1))) := by
      intro k l hkl
      refine Set.disjoint_left.mpr fun z hz hz' => hkl ?_
      have h₁ := (mul_lt_mul_iff_right₀ hc).mp (hz.1.trans_le hz'.2)
      have h₂ := (mul_lt_mul_iff_right₀ hc).mp (hz'.1.trans_le hz.2)
      norm_cast at h₁ h₂
      omega
    rw [← ENNReal.tsum_mul_left]
    refine (tsum_le_tsum hs).trans ?_
    rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) hd]
    refine lintegral_mono_set (iUnion_subset fun k z hz => ?_)
    exact (mul_nonneg hc.le (Nat.cast_nonneg k)).trans_lt hz.1
  have hsplit : ∫⁻ z, h z = (∫⁻ z in Ioi 0, h z) + ∫⁻ z in Ioi 0, h z := by
    rw [← lintegral_add_compl h (measurableSet_Ioi (a := (0:ℝ))), compl_Ioi]
    congr 1
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    rw [setLIntegral_congr (Iio_ae_eq_Iic (a := (0:ℝ))).symm,
      ← hmp.setLIntegral_comp_preimage measurableSet_Iio hm]
    simp [he]
  rw [tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable,
    tsum_eq_zero_add' CompleteLattice.summable, hsplit, mul_add]
  refine add_le_add ((le_of_eq ?_).trans hhalf) ((le_of_eq ?_).trans hhalf)
  · simp only [Nat.cast_zero, ite_true, zero_add]
    refine congrArg _ (tsum_congr fun k => ?_)
    rw [ite_eq_right (by positivity)]
    push_cast
    rfl
  · refine congrArg _ (tsum_congr fun k => ?_)
    rw [ite_eq_right (by omega), ← he]
    push_cast
    ring_nf

/-! ### Two speeds -/

/-- The lifted interval of speed w with center m/w, enlarged to phase radius 3d. -/
def transportOuter (N : ℝ) (w : ℕ) (m : ℤ) : Set ℝ := {t | |w*t - m| ≤ 3/(2*N)}

theorem transportOuter_eq {N : ℝ} {w : ℕ} (hw : 0 < w) (m : ℤ) :
    transportOuter N w m = Icc (m/w - 3/(2*N)/w) (m/w + 3/(2*N)/w) := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  ext t
  rw [transportOuter, mem_ofPred_eq, abs_le, mem_Icc, ← sub_div, ← add_div, div_le_iff₀ hw',
    le_div_iff₀ hw']
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

/-- The overlap depends only on the displacement index. -/
theorem transportOuter_inter {N : ℝ} {v w : ℕ} (hv : 0 < v) (hw : 0 < w) (i m : ℤ) :
    volume (transportOuter N v i ∩ transportOuter N w m) =
      transportOverlap (3/(2*N)/v) (3/(2*N)/w) ((v.gcd w:ℝ)/(v*w) * pairingIndex v w i m) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hg : (0:ℝ) < v.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_left w hv
  have e : (v.gcd w:ℝ)/(v*w) * pairingIndex v w i m = m/w - i/v := by
    simp only [pairingIndex, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Nat.cast_div (Nat.gcd_dvd_left v w) hg.ne', Nat.cast_div (Nat.gcd_dvd_right v w) hg.ne']
    field_simp
  rw [e, transportOuter_eq hv, transportOuter_eq hw, transportOverlap,
    ← measure_preimage_add_right volume ((i:ℝ)/v)]
  congr 1
  ext t
  simp only [mem_preimage, mem_inter_iff, mem_Icc]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

private theorem transport_residues {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) (g : ℕ) (j : ℤ) :
    ((Finset.range (a*g)).filter fun i : ℕ => (a:ℤ) ∣ j + i*b).card = g := by
  obtain ⟨s,t,hst⟩ := Nat.isCoprime_iff_coprime.mpr hab
  have ha' : (a:ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  obtain ⟨c,hc⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (-(j*t)) ha')
  have key (i : ℕ) : (a:ℤ) ∣ j + i*b ↔ i ≡ c [MOD a] := by
    have h₁ : (a:ℤ) ∣ (c:ℤ) + j*t := by
      refine ⟨-(-(j*t)/a), ?_⟩
      linarith [Int.emod_add_mul_ediv (-(j*t)) a]
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd]
    constructor <;> rintro ⟨k,hk⟩ <;> obtain ⟨l,hl⟩ := h₁
    · refine ⟨t*k + i*s - l, ?_⟩
      linear_combination t*hk - hl - (i:ℤ)*hst
    · refine ⟨b*k + b*l + j*s, ?_⟩
      linear_combination (b:ℤ)*hk + (b:ℤ)*hl - j*hst
  simp_rw [key]
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ ha]
  simp [Nat.mul_div_cancel_left _ ha]

private theorem transport_index_sum {v : ℕ} (hv : 0 < v) (w : ℕ) (f : ℤ → ℝ≥0∞) :
    ∑ i ∈ Finset.range v, ∑' m : ℤ, f (pairingIndex v w i m) = v.gcd w * ∑' j, f j := by
  classical
  have hg := Nat.gcd_pos_of_pos_left w hv
  have ha : 0 < v/v.gcd w := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_left _ _)) hg
  have hab := Nat.coprime_div_gcd_div_gcd hg
  have hv' : v/v.gcd w * v.gcd w = v := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h (i : ℕ) : ∑' m : ℤ, f (pairingIndex v w i m) =
      ∑' j : ℤ, if ((v/v.gcd w : ℕ):ℤ) ∣ j + i*((w/v.gcd w : ℕ):ℤ) then f j else 0 := by
    have hinj : Function.Injective (pairingIndex v w i) := fun m m' h => by
      simp only [pairingIndex, sub_left_inj] at h
      exact mul_right_cancel₀ (by exact_mod_cast ha.ne') h
    refine Eq.trans (tsum_congr fun m => ?_) (hinj.tsum_eq ?_)
    · exact (ite_eq_left ⟨m, by rw [pairingIndex]; ring⟩).symm
    · intro j hj
      obtain ⟨m,hm⟩ : ((v/v.gcd w : ℕ):ℤ) ∣ j + i*((w/v.gcd w : ℕ):ℤ) := by
        by_contra hn
        exact hj (ite_eq_right hn)
      exact ⟨m, by rw [pairingIndex]; linarith⟩
  simp_rw [h]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hc := transport_residues ha hab (v.gcd w) j
  rw [hv'] at hc
  rw [← Finset.sum_filter, Finset.sum_const, hc, nsmul_eq_mul]

/-- Enlarged intervals of two speeds with distinct centers, over all lifts of the second:
the total overlap is at most 9/N². -/
theorem transport_pair {N : ℝ} {v w : ℕ} (hN : 0 < N) (hv : 0 < v) (hw : 0 < w) :
    ∑ i ∈ Finset.range v, ∑' m : ℤ, (if pairingIndex v w i m = 0 then 0 else
      volume (transportOuter N v i ∩ transportOuter N w m)) ≤ ENNReal.ofReal (9/N^2) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hg : (0:ℝ) < v.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_left w hv
  have hc : (0:ℝ) < (v.gcd w:ℝ)/(v*w) := by positivity
  have h := transport_grid (transportOverlap_measurable (3/(2*N)/v) (3/(2*N)/w))
    (transportOverlap_neg _ _) (fun _ _ => transportOverlap_anti) hc
  rw [transportOverlap_integral, ← ENNReal.ofReal_mul (by positivity)] at h
  simp_rw [transportOuter_inter hv hw]
  rw [transport_index_sum hv w fun j => if j = 0 then 0 else
    transportOverlap (3/(2*N)/v) (3/(2*N)/w) ((v.gcd w:ℝ)/(v*w) * j)]
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [mul_left_comm]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_mul hc.le]
  congr 1
  field_simp
  norm_num

end LonelyRunner.Gain55
