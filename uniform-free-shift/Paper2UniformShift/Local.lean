module

public import Paper2UniformShift.Blocking
import Mathlib.Tactic

/-! # The local geometry of persistent pairs

A runner that is faster than both of its neighbours sees gaps with sum at least `2`; if the sum is
larger, then a still faster runner arrives from behind, and its speed is bounded below. A pair with a
small relative speed cannot be persistent when a much faster runner is behind it. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

variable {k : ℕ} {v : Fin k → ℤ} {α : Fin k → ℝ} {ε t : ℝ}

/-- The runner `I` is faster than its neighbours `J` (behind) and `L` (ahead). When `I` reaches `L`,
the gap behind it is not much smaller than `2`. -/
theorem overtake_aux (hv : Function.Injective v) (hk : 3 ≤ k) (hε : 0 < ε) {J I L : Fin k}
    (hJI : J ≠ I) (hB : ¬Bad v α ε J I t) {x y p r : ℝ} (hx : gp v α J I t = x)
    (hy : gp v α I L t = y) (hp : sl v J I = p) (hr : sl v L I = r) (hp0 : 0 < p) (hr0 : 0 < r)
    (hxε : 16 * ε ≤ x) (hx2 : x < 2) (hy0 : 0 ≤ y) (hy2 : y ≤ 2) :
    r * (1 - 2 * ε) * (2 - x) < p * y := by
  by_contra hcon
  rw [not_lt] at hcon
  have hL : Lift v α L I t (-y) := hy ▸ (lift_gp I L t).neg
  by_cases hA : r * (2 - x) ≤ p * (2 + y)
  · obtain ⟨T, hT⟩ : ∃ T, p * T = 2 - x := ⟨(2 - x) / p, by field_simp⟩
    have hT0 : 0 < T := pos_of_mul_pos_right (by rw [hT]; linarith) hp0.le
    obtain ⟨A, hAT⟩ : ∃ A, r * T = A := ⟨_, rfl⟩
    have hA0 : 0 < A := hAT ▸ mul_pos hr0 hT0
    have a1 : y ≤ (1 - 2 * ε) * A := by
      refine le_of_mul_le_mul_left ?_ hp0
      calc p * y ≤ r * (1 - 2 * ε) * (2 - x) := hcon
        _ = p * ((1 - 2 * ε) * A) := by rw [← hT, ← hAT]; ring
    have a2 : A ≤ 2 + y := by
      refine le_of_mul_le_mul_left ?_ hp0
      calc p * A = r * (2 - x) := by rw [← hT, ← hAT]; ring
        _ ≤ _ := hA
    have hεA := mul_pos hε hA0
    have hεx : 0 < ε * (2 - x) := mul_pos hε (by linarith)
    have hεx' : ε * (2 - x) ≤ 2 * ε := by nlinarith
    have a3 : A - 2 * (ε * A) - y ≤ 2 - 2 * (ε * (2 - x)) ∧
        (A - 2 * (ε * A) - y) + (A - y) < (2 - 2 * (ε * (2 - x))) + 2 := by
      rcases lt_or_ge p r with h | h
      · have b1 : 2 - x < A := by rw [← hT, ← hAT]; exact mul_lt_mul_of_pos_right h hT0
        have b2 : ε * (2 - x) < ε * A := mul_lt_mul_of_pos_left b1 hε
        exact ⟨by linarith, by linarith⟩
      · have b1 : A ≤ 2 - x := by rw [← hT, ← hAT]; exact mul_le_mul_of_nonneg_right h hT0.le
        exact ⟨by linarith, by linarith⟩
    refine not_blocked' hv hk hε (by linarith) hJI hB hL one_ne_zero hT0
      (f₁ := A - 2 * (ε * A) - y) (f₂ := A - y) (y₁ := 2 - 2 * (ε * (2 - x))) (y₂ := 2)
      (by rw [hr, ← hAT]; ring) (by rw [hr, ← hAT]; ring) ?_ (by rw [hp, hx]; linarith)
      (by linarith) (by linarith) a3.1 (by linarith) (by linarith) a3.2 (by linarith) le_rfl
    rw [hp, hx, ← hT]
    linear_combination hT
  · rw [not_le] at hA
    have hpr : p < r := by
      have h1 : p * (2 - x) < r * (2 - x) := by nlinarith
      exact lt_of_mul_lt_mul_right h1 (by linarith)
    obtain ⟨T, hT⟩ : ∃ T, (r - p) * T = x + y := ⟨(x + y) / (r - p), by
      have : r - p ≠ 0 := by linarith
      field_simp⟩
    have hT0 : 0 < T := pos_of_mul_pos_right (by rw [hT]; linarith) (by linarith : 0 ≤ r - p)
    obtain ⟨P, hP⟩ : ∃ P, p * T = P := ⟨_, rfl⟩
    have hP0 : 0 < P := hP ▸ mul_pos hp0 hT0
    have hA' : r * T = P + x + y := by rw [← hP]; linarith
    have hP2 : P ≤ 2 - x := by
      refine le_of_mul_le_mul_left ?_ (sub_pos.2 hpr)
      calc (r - p) * P = p * (x + y) := by rw [← hP, ← hT]; ring
        _ ≤ (r - p) * (2 - x) := by linarith
    have hεP := mul_pos hε hP0
    have hεP' : ε * P ≤ 2 * ε := by nlinarith
    have hεxy : 0 < ε * (x + y) := mul_pos hε (by linarith)
    have hεxy' : ε * (x + y) ≤ 4 * ε := by nlinarith
    refine not_blocked' hv hk hε (by linarith) hJI hB hL one_ne_zero hT0
      (f₁ := P + x - 2 * (ε * P) - 2 * (ε * (x + y))) (f₂ := P + x) (y₁ := P + x - 2 * (ε * P))
      (y₂ := P + x) ?_ (by rw [hr]; linarith) (by rw [hp, hx, ← hP]; ring)
      (by rw [hp, hx, ← hP]; ring) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
      (by linarith) (by linarith) (by linarith)
    rw [hr]
    linear_combination (1 - 2 * ε) * hA'

/-- The same after reversal of time. -/
theorem overtake_aux' (hv : Function.Injective v) (hk : 3 ≤ k) (hε : 0 < ε) {J I L : Fin k}
    (hIL : I ≠ L) (hB : ¬Bad v α ε I L t) {x y p r : ℝ} (hx : gp v α J I t = x)
    (hy : gp v α I L t = y) (hp : sl v J I = p) (hr : sl v L I = r) (hp0 : 0 < p) (hr0 : 0 < r)
    (hyε : 16 * ε ≤ y) (hy2 : y < 2) (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    p * (1 - 2 * ε) * (2 - y) < r * x :=
  overtake_aux (α := fun a => -α a) (t := -t) hv hk hε hIL.symm
    (by rwa [bad_reverse, neg_neg]) (by rwa [gp_reverse, neg_neg]) (by rwa [gp_reverse, neg_neg])
    hr hp hr0 hp0 hyε hy2 hx0 hx2

/-- **The gaps around a locally fastest runner have sum at least `2`**, up to a small error. -/
theorem two_sub_lt_add (hv : Function.Injective v) (hk : 3 ≤ k) (hε : 0 < ε) {J I L : Fin k}
    (hJI : J ≠ I) (hIL : I ≠ L) (hB : ¬Bad v α ε J I t) (hB' : ¬Bad v α ε I L t) {x y p r : ℝ}
    (hx : gp v α J I t = x) (hy : gp v α I L t = y) (hp : sl v J I = p) (hr : sl v L I = r)
    (hp0 : 0 < p) (hr0 : 0 < r) (hxε : 16 * ε ≤ x) (hx2 : x < 2) (hyε : 16 * ε ≤ y) (hy2 : y < 2) :
    2 - 8 * ε < x + y := by
  have h1 := overtake_aux hv hk hε hJI hB hx hy hp hr hp0 hr0 hxε hx2 (by linarith) hy2.le
  have h2 := overtake_aux' hv hk hε hIL hB' hx hy hp hr hp0 hr0 hyε hy2 (by linarith) hx2.le
  have hε1 : 0 < 1 - 2 * ε := by linarith
  have h3 := mul_lt_mul'' h1 h2 (by have : 0 < 2 - x := by linarith
                                    positivity)
    (by have : 0 < 2 - y := by linarith
        positivity)
  have h4 : (1 - 2 * ε) ^ 2 * ((2 - x) * (2 - y)) < x * y := by
    refine lt_of_mul_lt_mul_left ?_ (mul_pos hp0 hr0).le
    calc _ = r * (1 - 2 * ε) * (2 - x) * (p * (1 - 2 * ε) * (2 - y)) := by ring
      _ < _ := h3
      _ = _ := by ring
  have h5 : (2 - x) * (2 - y) ≤ 4 := by nlinarith
  have h6 : 0 < (2 - x) * (2 - y) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_nonneg (sq_nonneg ε) h6.le, mul_le_mul_of_nonneg_left h5 hε.le]

/-- **The runner that arrives from behind.** Let `d` be the distance from `I` to `L` at the moment when
the gap behind `I` reaches `2`. At a later time, when that distance is `y' < d / 2`, the predecessor `H`
of `I` is faster than `I` by at least `r / d`, where `r` is the speed excess of `I` over `L`. -/
theorem arrival (hv : Function.Injective v) (hk : 3 ≤ k) (hε : 0 < ε) {J I L H : Fin k}
    (hJI : J ≠ I) (hIL : I ≠ L) (hHI : H ≠ I) {s x y y' z p r d δ τ : ℝ}
    (hB : ¬Bad v α ε J I t) (hB₁ : ¬Bad v α ε I L (t + s)) (hB₂ : ¬Bad v α ε H I (t + s))
    (hx : gp v α J I t = x) (hy' : gp v α I L (t + s) = y')
    (hz : gp v α H I (t + s) = z) (hp : sl v J I = p) (hr : sl v L I = r)
    (hr0 : 0 < r) (hrp : r ≤ p) (hs : r * s = y - y') (hd : p * (y - d) = r * (2 - x))
    (hx0 : 0 ≤ x) (hx2 : x < 2) (hy2 : y ≤ 2 - 16 * ε) (hδ : δ ≤ d) (hδε : 100 * ε ≤ δ) (hδ1 : δ ≤ 1)
    (hy'0 : d / 4 < y') (hy'1 : y' < d / 2) (hz0 : τ ≤ z) (hz1 : z ≤ 2 - τ) (hτ : 4 * ε ≤ τ) :
    r ≤ d * sl v I H := by
  have hp0 : 0 < p := hr0.trans_le hrp
  have hd0 : 0 < d := by linarith
  have hz' : 0 < z := by linarith
  -- the time `D` at which the gap behind `I` is `2`
  obtain ⟨D, hD⟩ : ∃ D, p * D = 2 - x := ⟨(2 - x) / p, by field_simp⟩
  have hD0 : 0 < D := pos_of_mul_pos_right (by rw [hD]; linarith) hp0.le
  have hrD : r * D = y - d := by
    refine mul_left_cancel₀ hp0.ne' ?_
    calc p * (r * D) = r * (p * D) := by ring
      _ = _ := by rw [hD, hd]
  have hdy : d < y := by have := mul_pos hr0 hD0; linarith
  have hd2 : d ≤ 2 := by linarith
  have hsD : r * (s - D) = d - y' := by linarith
  have hsD0 : 0 < s - D := pos_of_mul_pos_right (by rw [hsD]; linarith) hr0.le
  have hε1 : 2 * ε ≤ 1 := by linarith
  have hεD : ε * (2 - x) ≤ 2 * ε := by nlinarith
  have hεD0 : 0 < ε * (2 - x) := mul_pos hε (by linarith)
  obtain ⟨u, hu⟩ : ∃ u, sl v I H = u := ⟨_, rfl⟩
  have hu' : sl v H I = -u := by rw [← hu, ← sl_neg]
  have hu0 : u ≠ 0 := hu ▸ sl_ne_zero hv hHI.symm
  -- the lift of `H` at time `t`
  have hLH : Lift v α H I t (z + u * s) := by
    have h := (lift_gp (v := v) (α := α) H I (t + s)).shift (-s)
    rw [hz, hu', add_neg_cancel_right] at h
    convert h using 1; ring
  rw [hu]
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · -- `H` cannot be slower than `I`
    exfalso
    obtain ⟨w, hw⟩ : ∃ w, w = -u := ⟨_, rfl⟩
    have hw0 : 0 < w := by linarith
    have hεw : 0 < ε * (w * D) := mul_pos hε (mul_pos hw0 hD0)
    have h1 : z < w * (s - D) + 2 * (ε * (w * D)) := by
      by_contra hcon
      rw [not_lt] at hcon
      have hwsD : 0 < w * (s - D) := mul_pos hw0 hsD0
      refine not_blocked' hv hk hε hε1 hJI hB hLH one_ne_zero hD0
        (f₁ := z - w * (s - D) - 2 * (ε * (w * D))) (f₂ := z - w * (s - D))
        (y₁ := 2 - 2 * (ε * (2 - x))) (y₂ := 2) (by rw [hu', hw]; ring) (by rw [hu', hw]; ring) ?_
        (by rw [hp, hx]; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) le_rfl
      rw [hp, hx, ← hD]
      linear_combination hD
    obtain ⟨T, hT⟩ : ∃ T, (1 - 2 * ε) * (w * T) = z := ⟨z / (w * (1 - 2 * ε)), by
      have : 1 - 2 * ε ≠ 0 := by linarith
      field_simp⟩
    have h1ε : 0 < 1 - 2 * ε := by linarith
    have hwT : 0 < w * T := pos_of_mul_pos_right (by rw [hT]; exact hz') h1ε.le
    have hT0 : 0 < T := pos_of_mul_pos_right hwT hw0.le
    have hrT : 0 < r * T := mul_pos hr0 hT0
    -- the distance to `L` when `I` and `H` meet
    have h2 : (1 - 2 * ε) * (r * T) < d - y' + 4 * ε := by
      refine lt_of_mul_lt_mul_left ?_ hw0.le
      calc w * ((1 - 2 * ε) * (r * T)) = r * z := by rw [← hT]; ring
        _ < r * (w * (s - D) + 2 * (ε * (w * D))) := mul_lt_mul_of_pos_left h1 hr0
        _ = w * (r * (s - D) + 2 * (ε * (r * D))) := by ring
        _ ≤ w * (d - y' + 4 * ε) := by
          rw [hsD, hrD]
          refine mul_le_mul_of_nonneg_left ?_ hw0.le
          have : ε * (y - d) ≤ ε * 2 := mul_le_mul_of_nonneg_left (by linarith) hε.le
          linarith
    have h3 : r * T ≤ 5 := by
      by_contra h
      have : (1 / 2 : ℝ) * 5 ≤ (1 - 2 * ε) * (r * T) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) h1ε.le
      linarith
    have h4 : ε * (r * T) ≤ ε * 5 := mul_le_mul_of_nonneg_left h3 hε.le
    have h5 : w * T ≤ 4 := by
      by_contra h
      have : (1 / 2 : ℝ) * 4 < (1 - 2 * ε) * (w * T) :=
        mul_lt_mul' (by linarith) (by linarith) (by norm_num) h1ε
      linarith
    have h6 : ε * (w * T) ≤ ε * 4 := mul_le_mul_of_nonneg_left h5 hε.le
    have h7 : 0 < ε * (w * T) := mul_pos hε hwT
    have hLL : Lift v α H L (t + s) (z + y') := hz ▸ hy' ▸ (lift_gp H I _).add (lift_gp I L _)
    have hsL : sl v H L = w - r := by
      rw [← sl_add H I L, hu', sl_neg L I, hr, hw]; ring
    have hsL' : sl v I L = -r := by rw [sl_neg L I, hr]
    refine not_blocked' hv hk hε hε1 hIL hB₁ hLL (neg_ne_zero.2 one_ne_zero) hT0
      (f₁ := y' + (1 - 2 * ε) * (r * T)) (f₂ := z + y' - w * T + r * T)
      (y₁ := y' + (1 - 2 * ε) * (r * T)) (y₂ := y' + r * T) ?_ (by rw [hsL]; ring)
      (by rw [hsL', hy']; ring) (by rw [hsL', hy']; ring) ?_ (by linarith) le_rfl (by linarith) ?_
      (by linarith) (by linarith) (by linarith)
    · rw [hsL]; linear_combination -hT
    · have := mul_pos h1ε hrT; linarith
    · have := mul_pos h1ε hrT; linarith
  · -- `H` is faster than `I`
    by_contra hcon
    rw [not_le] at hcon
    have hur : 0 < r + u := by linarith
    -- the meeting of `I` and `L` after time `t + s`
    have h1 : r * z - u * y' < 2 * ε * r * (z + y') := by
      by_contra h
      rw [not_lt] at h
      obtain ⟨T, hT⟩ : ∃ T, (r + u) * T = z + y' := ⟨(z + y') / (r + u), by field_simp⟩
      have hT0 : 0 < T := pos_of_mul_pos_right (by rw [hT]; linarith) hur.le
      have hA : 2 * (ε * (r * T)) ≤ r * T - y' := by
        refine le_of_mul_le_mul_left ?_ hur
        calc (r + u) * (2 * (ε * (r * T))) = 2 * ε * r * ((r + u) * T) := by ring
          _ ≤ r * z - u * y' := by rw [hT]; exact h
          _ = r * ((r + u) * T) - (r + u) * y' := by rw [hT]; ring
          _ = _ := by ring
      have hL : Lift v α L I (t + s) (-y') := hy' ▸ (lift_gp I L _).neg
      have hεr : 0 < ε * (r * T) := mul_pos hε (mul_pos hr0 hT0)
      have hεu : 0 < ε * (u * T) := mul_pos hε (mul_pos hpos hT0)
      have huT : 2 * (ε * (u * T)) ≤ u * T := by nlinarith [mul_pos hpos hT0]
      refine not_blocked' hv hk hε hε1 hHI hB₂ hL one_ne_zero hT0
        (f₁ := r * T - y' - 2 * (ε * (r * T))) (f₂ := r * T - y')
        (y₁ := z - u * T + 2 * (ε * (u * T))) (y₂ := z - u * T) (by rw [hr]; ring)
        (by rw [hr]; ring) (by rw [hu', hz]; ring) (by rw [hu', hz]; ring) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)
    -- the arrival of `H` between `J` and `I`
    have h2 : 2 - 2 * ε * (p + u) * D < z + u * (s - D) := by
      by_contra h
      rw [not_lt] at h
      have hεu : 0 < ε * (u * D) := mul_pos hε (mul_pos hpos hD0)
      have huD : 0 < u * (s - D) := mul_pos hpos hsD0
      have e : 2 * ε * (p + u) * D = 2 * (ε * (2 - x)) + 2 * (ε * (u * D)) := by rw [← hD]; ring
      rw [e] at h
      refine not_blocked' hv hk hε hε1 hJI hB hLH one_ne_zero hD0
        (f₁ := z + u * (s - D) + 2 * (ε * (u * D))) (f₂ := z + u * (s - D))
        (y₁ := 2 - 2 * (ε * (2 - x))) (y₂ := 2) (by rw [hu']; ring) (by rw [hu']; ring) ?_
        (by rw [hp, hx]; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) le_rfl
      rw [hp, hx, ← hD]
      linear_combination hD
    have h3 : r * (2 - 2 * ε * (p + u) * D) < r * z + u * (d - y') := by
      calc _ < r * (z + u * (s - D)) := mul_lt_mul_of_pos_left h2 hr0
        _ = r * z + u * (r * (s - D)) := by ring
        _ = _ := by rw [hsD]
    have h4 : r * (2 * ε * (p + u) * D) ≤ 4 * (ε * r) + 4 * (ε * u) := by
      calc _ = 2 * (ε * r) * (p * D) + 2 * (ε * u) * (r * D) := by ring
        _ ≤ 2 * (ε * r) * 2 + 2 * (ε * u) * 2 := by
          rw [hD, hrD]
          gcongr <;> linarith
        _ = _ := by ring
    have h5 : ε * r * (z + y') ≤ ε * r * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hε hr0).le
    have h6 : ε * u ≤ d * u / 100 := by
      have : 100 * ε * u ≤ d * u := mul_le_mul_of_nonneg_right (hδε.trans hδ) hpos.le
      linarith
    have h7 : ε * r ≤ r / 100 := by
      have : 100 * ε * r ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
      linarith
    nlinarith

/-- **A frozen pair.** The pair `(I, L)` has a small relative speed, and `H` is behind `I` and much
faster than both. Then the pair is not persistent. -/
theorem frozen_pair (hv : Function.Injective v) (hk : 3 ≤ k) (hε : 0 < ε) {I L H : Fin k}
    (hIL : I ≠ L) (hB : ¬Bad v α ε I L t) {z c σ u a M : ℝ} (hz : gp v α I L t = z)
    (hL : Lift v α H L t c) (hzc : z ≤ c) (hcM : c ≤ M) (ha : 0 < a) (hza : a ≤ z)
    (hz2 : z ≤ 2 - a) (hu : sl v L H = u) (hσ : |sl v I L| ≤ σ) (hσM : 2 * (σ * M) ≤ a * u)
    (hu0 : 0 < u) (hεM : 4 * (ε * M) ≤ a) (hε1 : 2 * ε ≤ 1) : False := by
  have hc0 : 0 < c := by linarith
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans hσ
  obtain ⟨T, hT⟩ : ∃ T, u * T = c := ⟨c / u, by field_simp⟩
  have hT0 : 0 < T := pos_of_mul_pos_right (by rw [hT]; exact hc0) hu0.le
  obtain ⟨q, hq⟩ : ∃ q, sl v I L = q := ⟨_, rfl⟩
  rw [hq] at hσ
  have hqT : |q * T| ≤ a / 2 := by
    refine le_of_mul_le_mul_left ?_ hu0
    calc u * |q * T| = |q| * (u * T) := by rw [abs_mul, abs_of_pos hT0]; ring
      _ ≤ σ * M := by rw [hT]; exact mul_le_mul hσ hcM hc0.le hσ0
      _ ≤ _ := by linarith
  have hu' : sl v H L = -u := by rw [← hu, ← sl_neg]
  have h1 : |(1 - 2 * ε) * (q * T)| ≤ a / 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * ε)]
    calc _ ≤ 1 * |q * T| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hqT
  have h2 : ε * c ≤ ε * M := mul_le_mul_of_nonneg_left hcM hε.le
  have h3 : 0 < ε * c := mul_pos hε hc0
  rw [abs_le] at hqT h1
  refine not_blocked' hv hk hε hε1 hIL hB hL one_ne_zero hT0 (f₁ := 2 * (ε * c)) (f₂ := 0)
    (y₁ := z + (1 - 2 * ε) * (q * T)) (y₂ := z + q * T) (by rw [hu', ← hT]; ring)
    (by rw [hu', ← hT]; ring) (by rw [hz, hq]; ring) (by rw [hz, hq]; ring) (by linarith) le_rfl
    (by linarith [h1.1]) (by linarith [hqT.1]) (by linarith) (by linarith [h1.1, hqT.1])
    (by linarith [h1.2]) (by linarith [hqT.2])

end Paper2
