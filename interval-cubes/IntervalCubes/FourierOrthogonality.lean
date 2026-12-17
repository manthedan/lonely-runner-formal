module

public import IntervalCubes.Definitions

/-! Orthogonality on the unit interval for a single harmonic. -/

@[expose] public section
noncomputable section
open Finset Real intervalIntegral
namespace IntervalCubes.Fourier

private lemma integral_wave (n : ℤ) :
    (∫ x in (0 : ℝ)..1, cos ((n * (2 * π)) * x)) = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · simp [h]
  have h' : (n : ℝ) * (2 * π) ≠ 0 := by positivity
  have hs : sin ((n : ℝ) * (2 * π)) = 0 := by
    convert sin_int_mul_pi (n * 2) using 2
    push_cast
    ring
  rw [integral_comp_mul_left cos h', integral_cos]
  simp [hs, h]

def phase (j v : ℕ) : ℝ := (j * v : ℕ) * (2 * π)

private lemma ortho {j v w : ℕ} (hj : 0 < j) (hv : 0 < v) :
    (∫ x in (0 : ℝ)..1, cos (phase j v * x) * cos (phase j w * x)) =
        (if v = w then 1/2 else 0) ∧
    (∫ x in (0 : ℝ)..1, sin (phase j v * x) * sin (phase j w * x)) =
        (if v = w then 1/2 else 0) := by
  have hplus : (∫ x in (0 : ℝ)..1,
      cos (phase j v * x) * cos (phase j w * x) -
      sin (phase j v * x) * sin (phase j w * x)) = 0 := by
    have hn : (↑(j * v) + ↑(j * w) : ℤ) ≠ 0 := by positivity
    have h := integral_wave (↑(j * v) + ↑(j * w))
    rw [ite_eq_right hn] at h
    simp only [Int.cast_add, Int.cast_natCast, add_mul, cos_add] at h
    exact h
  have hminus : (∫ x in (0 : ℝ)..1,
      cos (phase j v * x) * cos (phase j w * x) +
      sin (phase j v * x) * sin (phase j w * x)) = if v = w then 1 else 0 := by
    have hn : (↑(j * v) - ↑(j * w) : ℤ) = 0 ↔ v = w := by
      rw [sub_eq_zero, Nat.cast_inj, Nat.mul_right_inj hj.ne']
    have h := integral_wave (↑(j * v) - ↑(j * w))
    simp only [hn, Int.cast_sub, Int.cast_natCast, sub_mul, cos_sub] at h
    exact h
  rw [integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)] at hplus
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)] at hminus
  split_ifs at * <;> constructor <;> linarith

private lemma integral_sq_sum (B : Finset ℕ) (F : ℕ → ℝ → ℝ) (c : ℕ → ℝ)
    (hc : ∀ v, Continuous (F v))
    (ho : ∀ v ∈ B, ∀ w ∈ B,
      (∫ t in (0 : ℝ)..1, F v t * F w t) = if v = w then 1/2 else 0) :
    (∫ t in (0 : ℝ)..1, (∑ v ∈ B, c v * F v t)^2) = ∑ v ∈ B, (c v)^2 / 2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun v hv => ?_
    rw [integral_finsetSum]
    · simp_rw [mul_mul_mul_comm (c v) _ (c _) _, integral_const_mul]
      rw [sum_eq_single_of_mem v hv]
      · rw [ho v hv v hv, ite_eq_left rfl]; ring
      · intro w hw hne
        rw [ho v hv w hw, ite_eq_right (Ne.symm hne), mul_zero]
    · intro w _
      apply Continuous.intervalIntegrable
      fun_prop
  · intro v _
    apply Continuous.intervalIntegrable
    fun_prop

def C (B : Finset ℕ) (j : ℕ) (t : ℝ) : ℝ :=
  ∑ v ∈ B, cos (phase j v * t)

def S (B : Finset ℕ) (j : ℕ) (t : ℝ) : ℝ :=
  ∑ v ∈ B, (2 * π * v) * sin (phase j v * t)

lemma Csq {B : Finset ℕ} {j T : ℕ} (hB : B ⊆ Icc 1 T) (hj : 0 < j) :
    (∫ t in (0 : ℝ)..1, C B j t ^ 2) = B.card / 2 := by
  have e := integral_sq_sum B (fun v t => cos (phase j v * t)) (fun _ => 1)
    (by intro; fun_prop) (fun v hv _ _ => (ortho hj (mem_Icc.mp (hB hv)).1).1)
  simpa [C, div_eq_mul_inv] using e

lemma Ssq {B : Finset ℕ} {j T : ℕ} (hB : B ⊆ Icc 1 T) (hj : 0 < j) :
    (∫ t in (0 : ℝ)..1, S B j t ^ 2) ≤ B.card * (20 * (T : ℝ)^2) := by
  have e := integral_sq_sum B (fun v t => sin (phase j v * t)) (fun v => 2 * π * v)
    (by intro; fun_prop) (fun v hv _ _ => (ortho hj (mem_Icc.mp (hB hv)).1).2)
  unfold S
  rw [e]
  refine le_trans (sum_le_sum (g := fun _ => 20 * (T : ℝ)^2) ?_) ?_
  · intro v hv
    have h : (v : ℝ) ≤ T := by exact_mod_cast (mem_Icc.mp (hB hv)).2
    calc
      _ ≤ (2 * 3.15 * (T : ℝ))^2 / 2 := by gcongr; exact pi_lt_d2.le
      _ ≤ _ := by nlinarith [sq_nonneg (T : ℝ)]
  · simp

end IntervalCubes.Fourier
