module

public import EvenCubes.Nonunit

/-! # The nonunit contribution in §3

Integrate both strict level sets over the open half-interval. Each
nonunit is charged to at least one prime, and the profile is nonnegative.
All sums below are unnormalized.
-/

@[expose] public section

namespace EvenCubes.Nonunit

open MeasureTheory Set
open scoped Finset

private noncomputable def high (x : ℝ) : ℝ → ℝ :=
  (Ioi ((1 - x) / 2)).indicator (fun _ => (1 : ℝ))

private noncomputable def low (x : ℝ) : ℝ → ℝ :=
  (Iio x).indicator (fun _ => (1 : ℝ))

private theorem integrable_half (c : ℝ) :
    IntegrableOn (fun _ => c) (Ioo 0 (1 / 2 : ℝ)) volume :=
  integrableOn_const (by simp [Real.volume_Ioo])

private theorem integral_high {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) :
    ∫ t in Ioo 0 (1 / 2), high x t = x / 2 := by
  unfold high
  rw [setIntegral_indicator measurableSet_Ioi, setIntegral_const, Ioo_inter_Ioi,
    Real.volume_real_Ioo, smul_eq_mul, mul_one,
    max_eq_right (by linarith : 0 ≤ (1 - x) / 2), max_eq_left (by linarith)]
  ring

private theorem integral_low {x : ℝ} (h : 0 ≤ x) :
    ∫ t in Ioo 0 (1 / 2), low x t = min x (1 / 2) := by
  unfold low
  rw [setIntegral_indicator measurableSet_Iio, setIntegral_const, Ioo_inter_Iio,
    Real.volume_real_Ioo, smul_eq_mul, mul_one, sub_zero, min_comm,
    max_eq_left (le_min h (by norm_num))]

variable {g p c : ℕ} [NeZero g] {U : Finset (ZMod g)} {f : ZMod g → ℝ}

/-- Integrated form of (8) for one tested prime. -/
theorem prime_bound (hd : p ∣ g) (hp : 5 ≤ p)
    (hc0 : 0 < c) (hc : ∀ r ∈ g.primeFactors, c ≤ r)
    (hu : ∀ i ∈ U, ¬ p ∣ i.val)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) (hsym : ∀ i, f (-i) = f i)
    (htriple : ∀ i ∈ U, ∀ j, 0 < f i → 0 < f j → 0 < f (i+j) →
      f i + f j + f (i+j) ≤ 1)
    (hs : (#(U.filter fun i => 0 < f i) : ℝ) ≤ 2 / 5 * g) :
    (∑ i ∈ multiples g p, f i) +
      4 * (1 / ((p : ℝ) - 1)) * (∑ i ∈ U, min (f i) (1 / 2)) ≤
        (1 + 1 / (c : ℝ)) * (1 / (p : ℝ)) * g := by
  have hi (i : ZMod g) (_ : i ∈ multiples g p) :
      IntegrableOn (high (f i)) (Ioo 0 (1 / 2)) volume :=
    (integrable_half 1).indicator measurableSet_Ioi
  have lo (i : ZMod g) (_ : i ∈ U) :
      IntegrableOn (low (f i)) (Ioo 0 (1 / 2)) volume :=
    (integrable_half 1).indicator measurableSet_Iio
  have hh := integrable_finsetSum _ hi
  have hl := integrable_finsetSum _ lo
  have hl' := hl.const_mul (2 * (1 / ((p : ℝ) - 1)))
  have hle : ∀ t ∈ Ioo 0 (1 / 2 : ℝ),
      (∑ i ∈ multiples g p, high (f i) t) +
        2 * (1 / ((p : ℝ) - 1)) * (∑ i ∈ U, low (f i) t) ≤
          (1 + 1 / (c : ℝ)) * (1 / (p : ℝ)) * g := by
    intro t ht
    have he (i : ZMod g) : (1 - f i) / 2 < t ↔ 1 - 2 * t < f i := by
      constructor <;> intro <;> linarith
    simp only [high, low, indicator_apply, mem_Ioi, mem_Iio, he, Finset.sum_boole]
    exact level_bound hd hp hc0 hc hu hsym htriple hs ht.1 ht.2
  have h := setIntegral_mono_on (hh.add hl') (integrable_half _) measurableSet_Ioo hle
  simp only [Pi.add_apply] at h
  rw [integral_add hh hl', integral_const_mul, integral_finsetSum _ hi,
    integral_finsetSum _ lo, setIntegral_const, Real.volume_real_Ioo, smul_eq_mul,
    sub_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  simp_rw [fun i => integral_high (hf0 i) (hf1 i), fun i => integral_low (hf0 i),
    ← Finset.sum_div] at h
  linarith

open Finset

variable {T : Finset ℕ}

private theorem total_bound (hu : ∀ i, i ∈ U ↔ ∀ p ∈ T, ¬ p ∣ i.val)
    (hf0 : ∀ i, 0 ≤ f i) :
    (∑ i, f i) ≤ (∑ p ∈ T, ∑ i ∈ multiples g p, f i) + (∑ i ∈ U, f i) := by
  rw [← sum_sdiff (subset_univ U)]
  apply add_le_add_left
  simp_rw [multiples, sum_filter]
  rw [sum_comm]
  have hpos (i : ZMod g) (p : ℕ) : 0 ≤ if p ∣ i.val then f i else 0 :=
    by split <;> simp [hf0]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (sdiff_subset)
    fun i _ _ => sum_nonneg fun p _ => hpos i p)
  intro i hi
  have hn := (mem_sdiff.mp hi).2
  rw [hu] at hn
  push Not at hn
  obtain ⟨p, hp, hd⟩ := hn
  refine le_trans ?_ (single_le_sum (f := fun p => if p ∣ i.val then f i else 0)
    (fun p _ => hpos i p) hp)
  simp [hd]

omit [NeZero g] in
private theorem split_profile (U : Finset (ZMod g)) (f : ZMod g → ℝ) :
    (∑ i ∈ U, f i) = (∑ i ∈ U, min (f i) (1 / 2)) + ∑ i ∈ U, max (f i - 1 / 2) 0 := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (f i) (1 / 2) with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]

/-- Equation (9), multiplied by `g`. -/
theorem profile_bound (hT : T ⊆ g.primeFactors)
    (hc0 : 5 ≤ c) (hc : ∀ r ∈ g.primeFactors, c ≤ r)
    (hu : ∀ i, i ∈ U ↔ ∀ p ∈ T, ¬ p ∣ i.val)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) (hsym : ∀ i, f (-i) = f i)
    (htriple : ∀ i ∈ U, ∀ j, 0 < f i → 0 < f j → 0 < f (i+j) →
      f i + f j + f (i+j) ≤ 1)
    (hs : (#(U.filter fun i => 0 < f i) : ℝ) ≤ 2 / 5 * g) :
    (∑ i, f i) ≤
      (1 + 1 / (c : ℝ)) * (∑ p ∈ T, 1 / (p : ℝ)) * g +
      (1 - 4 * ∑ p ∈ T, 1 / ((p : ℝ) - 1)) * (∑ i ∈ U, min (f i) (1 / 2)) +
      ∑ i ∈ U, max (f i - 1 / 2) 0 := by
  have h := sum_le_sum (s := T) fun p hp =>
    prime_bound (Nat.mem_primeFactors.mp (hT hp)).2.1 (hc0.trans (hc p (hT hp)))
      (by omega : 0 < c) hc (fun i hi => (hu i).mp hi p hp) hf0 hf1 hsym htriple hs
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← sum_mul, ← mul_sum] at h
  have hu' := total_bound hu hf0
  rw [split_profile U f] at hu'
  linarith

end EvenCubes.Nonunit
