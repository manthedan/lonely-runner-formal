module

public import Mathlib

/-! # A threshold for a finite profile

Integration over the open half-interval keeps both level sets strict. -/

@[expose] public section

namespace EvenCubes

open MeasureTheory Set
open scoped Finset

private noncomputable def levelCount (x t : ℝ) : ℝ :=
  (Ioi (1 - x)).indicator (fun _ => (1 : ℝ)) t +
  (Iio x).indicator (fun _ => (1 : ℝ)) t

private theorem half_integrable (c : ℝ) :
    IntegrableOn (fun _ => c) (Ioo 0 (1 / 2 : ℝ)) volume :=
  integrableOn_const (by simp [Real.volume_Ioo])

private theorem levelCount_integrable (x : ℝ) :
    IntegrableOn (levelCount x) (Ioo 0 (1 / 2)) volume :=
  ((half_integrable 1).indicator (measurableSet_Ioi (a := 1 - x))).add
    ((half_integrable 1).indicator (measurableSet_Iio (a := x)))

private theorem levelCount_integral {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∫ t in Ioo 0 (1 / 2), levelCount x t = x := by
  unfold levelCount
  rw [integral_add ((half_integrable 1).indicator (measurableSet_Ioi (a := 1 - x)))
      ((half_integrable 1).indicator (measurableSet_Iio (a := x))),
    setIntegral_indicator measurableSet_Ioi, setIntegral_indicator measurableSet_Iio,
    setIntegral_const, setIntegral_const, Ioo_inter_Ioi, Ioo_inter_Iio,
    Real.volume_real_Ioo, Real.volume_real_Ioo, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, sub_zero, max_eq_right (sub_nonneg.mpr hx')]
  rcases le_total x (1 / 2) with h|h
  · rw [min_eq_right h, max_eq_left hx, max_eq_right (by linarith), zero_add]
  · rw [min_eq_left h, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
      max_eq_left (by linarith)]
    ring

/-- The two complementary superlevel sets used in the second half of Lemma 1. -/
theorem exists_threshold {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1)
    (h : (Fintype.card α : ℝ) / 3 < ∑ i, f i) :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧
      2 * Fintype.card α < 3 * (#(Finset.univ.filter fun i => 1 - t < f i) +
        #(Finset.univ.filter fun i => t < f i)) := by
  by_contra! hbad
  have hi (i : α) (_ : i ∈ Finset.univ) := levelCount_integrable (f i)
  have hs : IntegrableOn (fun t => ∑ i, levelCount (f i) t) (Ioo 0 (1 / 2)) volume :=
    integrable_finsetSum _ hi
  have hle : ∀ t ∈ Ioo 0 (1 / 2 : ℝ), ∑ i, levelCount (f i) t ≤ 2 * Fintype.card α / 3 := by
    intro t ht
    have bad := hbad t ht.1 ht.2
    have hr : (3 : ℝ) * ((#(Finset.univ.filter fun i => 1 - t < f i) : ℝ) +
        #(Finset.univ.filter fun i => t < f i)) ≤ 2 * Fintype.card α := by exact_mod_cast bad
    have heq (i : α) : 1 - f i < t ↔ 1 - t < f i := by constructor <;> intro <;> linarith
    simp only [levelCount, indicator_apply, mem_Ioi, mem_Iio, heq,
      Finset.sum_add_distrib, Finset.sum_boole]
    linarith
  have hc := setIntegral_mono_on hs (half_integrable _) measurableSet_Ioo hle
  rw [integral_finsetSum _ hi, setIntegral_const, Real.volume_real_Ioo, smul_eq_mul,
    sub_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hc
  simp_rw [fun i => levelCount_integral (hf i) (hf' i)] at hc
  linarith

end EvenCubes
