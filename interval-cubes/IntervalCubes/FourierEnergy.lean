module

public import IntervalCubes.FourierOrthogonality

/-! A three-harmonic detector and its two integral estimates. -/

@[expose] public section
noncomputable section
open Finset Real intervalIntegral
namespace IntervalCubes.Fourier

def G (B : Finset ℕ) (t : ℝ) : ℝ := 3 * C B 1 t - 3 * C B 2 t + C B 3 t

def D (B : Finset ℕ) (t : ℝ) : ℝ := -3 * S B 1 t + 6 * S B 2 t - 3 * S B 3 t

@[fun_prop] lemma continuous_C (B : Finset ℕ) (j : ℕ) : Continuous (C B j) := by
  unfold C
  fun_prop

@[fun_prop] lemma continuous_S (B : Finset ℕ) (j : ℕ) : Continuous (S B j) := by
  unfold S
  fun_prop

@[fun_prop] lemma continuous_G (B : Finset ℕ) : Continuous (G B) := by
  unfold G
  fun_prop

@[fun_prop] lemma continuous_D (B : Finset ℕ) : Continuous (D B) := by
  unfold D
  fun_prop

lemma hasDerivAt_C (B : Finset ℕ) (j : ℕ) (t : ℝ) :
    HasDerivAt (C B j) (- (j : ℝ) * S B j t) t := by
  unfold S C
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro v _
  convert ((hasDerivAt_id' t).const_mul (phase j v)).cos using 1
  unfold phase
  push_cast
  ring

lemma hasDerivAt_G (B : Finset ℕ) (t : ℝ) : HasDerivAt (G B) (D B t) t := by
  convert (((hasDerivAt_C B 1 t).const_mul 3).sub
    ((hasDerivAt_C B 2 t).const_mul 3)).add (hasDerivAt_C B 3 t) using 1
  · rfl
  unfold D
  push_cast
  ring

private lemma three_squares (f g h p : ℝ → ℝ) (a b c : ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hp : Continuous p)
    (hsq : ∀ x, p x ^ 2 ≤ a * (f x)^2 + b * (g x)^2 + c * (h x)^2) :
    (∫ t in (0 : ℝ)..1, p t ^ 2) ≤ a * (∫ t in (0 : ℝ)..1, f t ^ 2) +
    b * (∫ t in (0 : ℝ)..1, g t ^ 2) + c * (∫ t in (0 : ℝ)..1, h t ^ 2) := by
  refine (integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) (fun x _ => hsq x)).trans ?_
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    integral_const_mul, integral_const_mul, integral_const_mul]

lemma Gsq {B : Finset ℕ} {T : ℕ} (hB : B ⊆ Icc 1 T) :
    (∫ t in (0 : ℝ)..1, G B t ^ 2) ≤ 49 * B.card / 2 := by
  refine (three_squares (C B 1) (C B 2) (C B 3) (G B) 21 21 7
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_).trans ?_
  · intro t
    unfold G
    linarith only [sq_nonneg (C B 1 t + C B 2 t), sq_nonneg (C B 1 t - C B 3 t),
      sq_nonneg (C B 2 t + C B 3 t)]
  · rw [Csq hB (by decide : 0 < 1), Csq hB (by decide : 0 < 2), Csq hB (by decide : 0 < 3)]
    linarith

lemma Dsq {B : Finset ℕ} {T : ℕ} (hB : B ⊆ Icc 1 T) :
    (∫ t in (0 : ℝ)..1, D B t ^ 2) ≤ 2880 * B.card * (T : ℝ)^2 := by
  refine (three_squares (S B 1) (S B 2) (S B 3) (D B) 36 72 36
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_).trans ?_
  · intro t
    unfold D
    linarith only [sq_nonneg (S B 1 t + S B 2 t), sq_nonneg (S B 1 t - S B 3 t),
      sq_nonneg (S B 2 t + S B 3 t)]
  · linarith only [Ssq hB (by decide : 0 < 1), Ssq hB (by decide : 0 < 2),
      Ssq hB (by decide : 0 < 3)]

def energy (B : Finset ℕ) (T t : ℝ) :=
  3 * T * G B t ^ 2 + (12 * T * G B t ^ 2 + D B t ^ 2 / (12*T))

@[fun_prop] lemma continuous_energy (B : Finset ℕ) (T : ℝ) : Continuous (energy B T) := by
  unfold energy
  fun_prop

lemma energy_le {B : Finset ℕ} {T : ℕ} (hT : 0 < (T : ℝ))
    (hB : B ⊆ Icc 1 T) (hcard : 3 * (B.card : ℝ) ≤ T) :
    (∫ t in (0 : ℝ)..1, energy B T t) ≤ 203 * (T : ℝ)^2 := by
  unfold energy
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    integral_const_mul, integral_const_mul, integral_div]
  have hg := mul_le_mul_of_nonneg_left (Gsq hB) hT.le
  have hd : (∫ t in (0 : ℝ)..1, D B t ^ 2) / (12*T) ≤ 240 * B.card * (T : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [Dsq hB]
  nlinarith only [hd, hg, mul_le_mul_of_nonneg_right hcard hT.le, sq_nonneg (T : ℝ)]

end IntervalCubes.Fourier
