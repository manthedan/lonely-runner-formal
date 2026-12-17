module

public import Gain55.Interfaces

@[expose] public section

open Finset
namespace LonelyRunner.Gain55

/-- The endpoint estimate before (32). Since 0.4 T ≤ A, the coefficient
of q is bounded by A a − θ. Split by its sign, without dividing by a. -/
theorem small_prime_scalar {A T a q e θ : ℝ} (hT : 0 ≤ T) (hA : T/2 ≤ A)
    (hq : 0 ≤ q) (he : 0 ≤ e) (hcap : q + e ≤ a) :
    A*q^2 + 0.4*T*q*e - θ*q ≤ max 0 (A*a^2 - θ*a) := by
  have hs : A*q + 0.4*T*e ≤ A*a := by
    have h1 := mul_le_mul_of_nonneg_left hcap (show 0 ≤ A by linarith)
    have h2 := mul_le_mul_of_nonneg_right (show 0.4*T ≤ A by linarith) he
    linarith
  calc
    _ = q * (A*q + 0.4*T*e - θ) := by ring
    _ ≤ q * (A*a - θ) := mul_le_mul_of_nonneg_left (sub_le_sub_right hs θ) hq
    _ ≤ _ := by
      rcases le_total (A*a - θ) 0 with h|h
      · exact le_max_of_le_left (mul_nonpos_of_nonneg_of_nonpos hq h)
      · apply le_max_of_le_right
        calc
          _ ≤ a * (A*a - θ) := mul_le_mul_of_nonneg_right (by linarith) h
          _ = _ := by ring

/-- Use the first endpoint for every ordered pair. -/
theorem small_prime_edge {U : Finset ℕ} {w : ℕ → ℝ} (C : ℕ → ℝ) (N : ℝ)
    (hw : ∀ u ∈ U, 0 ≤ w u) :
    selEdge N w (fun u v => min (C u) (C v)) U ≤
      selMass N w U * selMass N (fun u => w u * C u) U := by
  unfold selEdge selMass
  calc
    _ ≤ (N^2)⁻¹ * ∑ u ∈ U, ∑ v ∈ U, w u * w v * C u :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (hw u hu) (hw v hv)))
        (by positivity)
    _ = _ := by
      simp only [show ∀ u v, w u * w v * C u = w u * C u * w v from fun u v => by ring,
        ← mul_sum, ← sum_mul]
      ring

/-- One small prime's contribution to (32), with U the selected multiples. -/
theorem small_prime : SmallPrimeTarget := by
  intro U w C N A T a e θ hN hT hA he hw hC hcap
  let q := selMass N w U
  let r := selMass N (fun u => w u * (C u - A)) U
  have hq : 0 ≤ q := mul_nonneg (inv_pos.mpr hN).le (sum_nonneg hw)
  have hr : 0 ≤ r := mul_nonneg (inv_pos.mpr hN).le
    (sum_nonneg fun u hu => mul_nonneg (hw u hu) (sub_nonneg.mpr (hC u hu)))
  have splitC : selMass N (fun u => w u * C u) U = r + q*A := by
    simp only [r, q, selMass, mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  have splitH : selMass N (fun u => w u * (θ + a * (C u - A))) U = q*θ + a*r := by
    unfold r q selMass
    simp only [mul_add, sum_add_distrib, ← sum_mul,
      show ∀ u, w u * (a * (C u - A)) = a * (w u * (C u - A)) from fun u => by ring,
      ← mul_sum]
    ring
  have edge := small_prime_edge C N hw
  rw [splitC] at edge
  rw [splitH]
  have ha : q ≤ a := (le_add_of_nonneg_right he).trans hcap
  have bound := small_prime_scalar (θ := θ) hT hA hq he hcap
  change selEdge N w _ U + 0.4*T*q*e ≤ _
  change selEdge N w _ U ≤ q * (r + q*A) at edge
  linarith [mul_le_mul_of_nonneg_right ha hr]

end LonelyRunner.Gain55
