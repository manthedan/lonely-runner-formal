module

public import IntervalCubes.FourierEnergy

/-! Outside the open middle third the detector is at least one. -/

@[expose] public section
noncomputable section
open Finset Real
namespace IntervalCubes.Fourier

private lemma first_third {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 2 * π / 3) :
    -(1/2) ≤ cos x := by
  have he : cos (2 * π / 3) = -(1/2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  rw [← he]
  exact cos_le_cos_of_nonneg_of_le_pi h (by linarith [pi_pos]) hx

private lemma outside_arc {d u v : ℕ} (hd : 0 < d) (h : ¬ arc d u v) :
    -(1/2) ≤ cos (phase 1 v * (u / (d : ℝ))) := by
  let r := u * v % d
  let q := u * v / d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : (r : ℝ) < d := by exact_mod_cast Nat.mod_lt _ hd
  have e : (r : ℝ) + d * q = (u : ℝ) * v := by exact_mod_cast Nat.mod_add_div (u*v) d
  have ex : phase 1 v * (u / (d : ℝ)) = 2 * π * r / d + q * (2 * π) := by
    simp only [phase, one_mul]
    field_simp
    linarith only [e]
  rw [ex, cos_add_nat_mul_two_pi]
  have h' : 3 * r ≤ d ∨ 2 * d ≤ 3 * r := by unfold arc at h; dsimp [r]; omega
  rcases h' with hl | hu
  · apply first_third (by positivity)
    have hl' : 3 * (r : ℝ) ≤ d := by exact_mod_cast hl
    field_simp
    linarith
  · rw [← cos_two_pi_sub]
    apply first_third
    · rw [sub_nonneg, div_le_iff₀ hd']
      gcongr
    · have hu' : 2 * (d : ℝ) ≤ 3 * r := by exact_mod_cast hu
      field_simp
      linarith

private lemma factor (x : ℝ) :
    1 - (3 * cos x - 3 * cos (2*x) + cos (3*x)) =
      4 * (-cos x - 1/2) * (1 - cos x)^2 := by
  rw [cos_two_mul, cos_three_mul]
  ring

private lemma penalty {d u : ℕ} (hd : 0 < d) (v : ℕ) :
    let t := (u : ℝ) / d
    1 - 8 * (if arc d u v then (1 : ℝ) else 0) ≤
      3 * cos (phase 1 v * t) - 3 * cos (phase 2 v * t) + cos (phase 3 v * t) := by
  intro t
  let x := phase 1 v * t
  have he2 : phase 2 v * t = 2*x := by simp [x, phase]; ring
  have he3 : phase 3 v * t = 3*x := by simp [x, phase]; ring
  rw [he2, he3]
  by_cases h : arc d u v
  · rw [ite_eq_left h]
    change _ ≤ 3 * cos x - 3 * cos (2 * x) + cos (3 * x)
    linarith only [neg_one_le_cos x, cos_le_one (2*x), neg_one_le_cos (3*x)]
  · rw [ite_eq_right h]
    have hc : -(1/2) ≤ cos x := outside_arc hd h
    have hn : 4 * (-cos x - 1/2) * (1 - cos x)^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc]) (sq_nonneg _)
    change _ ≤ 3 * cos x - 3 * cos (2 * x) + cos (3 * x)
    linarith only [hn, factor x]

lemma detector {d u : ℕ} (B : Finset ℕ) (hd : 0 < d) :
    B.card - 8 * ((B.filter (arc d u)).card : ℝ) ≤ G B (u / (d : ℝ)) := by
  have hh := sum_le_sum (s := B) (fun v _ => penalty (u := u) hd v)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, sum_boole,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at hh
  exact hh

end IntervalCubes.Fourier
