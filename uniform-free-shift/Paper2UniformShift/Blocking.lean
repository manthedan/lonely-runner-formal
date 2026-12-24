module

public import Paper2UniformShift.Persistence
import Mathlib.Tactic

/-! # Obstructions from a third runner

If a pair is persistent (`¬Bad`), then no third runner can stay strictly between the two on a final
part `[(1 - 2ε)T, T]` of the time from the present to time `T`. All geometric statements used in the
proof of the uniform separation are consequences of this one fact. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

variable {k : ℕ} {v : Fin k → ℤ} {α : Fin k → ℝ} {i j m : Fin k} {t ε : ℝ}

/-- The defining property of persistent pairs, for real intervals. -/
theorem volume_le_of_not_bad (hε : 0 < ε) (h : ¬Bad v α ε i j t) {a b : ℝ} (hab : a < b)
    (ha : a ≤ gp v α i j t) (hb : gp v α i j t ≤ b) :
    volume (Ioo a b ∩ {y | y ∈ Ioo 0 2 ∧ ¬Succ v α i j (jt v α y i j t)})
      ≤ ENNReal.ofReal (ε * (b - a)) := by
  by_contra hlt
  obtain ⟨r, h1, h2, h3⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
  have h4 : ε * (b - a) < r := (ofReal_lt_ofReal_iff_of_nonneg (by nlinarith)).1 h2
  obtain ⟨η, hη⟩ : ∃ η, η = (r / ε - (b - a)) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    have : b - a < r / ε := by rw [lt_div_iff₀ hε]; linarith
    rw [hη]; linarith
  obtain ⟨a', h5, h6⟩ := exists_rat_btwn (by linarith : a - η < a)
  obtain ⟨b', h7, h8⟩ := exists_rat_btwn (by linarith : b < b + η)
  refine h ⟨a', b', by linarith, by linarith, ?_⟩
  calc ENNReal.ofReal (ε * (b' - a')) ≤ ENNReal.ofReal r := by
        refine ofReal_le_ofReal ?_
        have h9 : (b' : ℝ) - a' ≤ r / ε := by rw [hη] at h5 h8; linarith
        calc _ ≤ ε * (r / ε) := by gcongr
          _ = r := by field_simp
    _ < _ := h3
    _ ≤ _ := measure_mono (inter_subset_inter_left _ (Ioo_subset_Ioo h6.le h7.le))

/-- A linear function that is nonnegative at both ends, and not zero at both, is positive inside. -/
theorem pos_of_ends {c q s₁ s₂ s : ℝ} (h1 : 0 ≤ c + q * s₁) (h2 : 0 ≤ c + q * s₂)
    (h3 : 0 < (c + q * s₁) + (c + q * s₂)) (hs : s ∈ Ioo s₁ s₂) : 0 < c + q * s := by
  have h4 := mul_nonneg h1 (sub_nonneg.2 hs.2.le)
  have h5 := mul_nonneg h2 (sub_nonneg.2 hs.1.le)
  have h6 : (c + q * s) * (s₂ - s₁) = (c + q * s₁) * (s₂ - s) + (c + q * s₂) * (s - s₁) := by ring
  have h7 : 0 < s₂ - s₁ := by linarith [hs.1, hs.2]
  have h8 : 0 < (c + q * s) * (s₂ - s₁) := by
    rw [h6]
    rcases h1.eq_or_lt with h9 | h9
    · have : 0 < c + q * s₂ := by linarith
      nlinarith [mul_pos this (sub_pos.2 hs.1)]
    · nlinarith [mul_pos h9 (sub_pos.2 hs.2)]
  exact pos_of_mul_pos_left h8 h7.le

/-- **No blocking.** A runner `m` whose lift is at distance `c` behind runner `j` cannot be strictly
between `i` and `j` during the last part of a time interval of length `T`. The direction of time is
the sign of `θ`. -/
theorem not_blocked (hv : Function.Injective v) (hk : 3 ≤ k) (hε : 0 < ε) (hij : i ≠ j)
    (hB : ¬Bad v α ε i j t) {c θ T : ℝ} (hL : Lift v α m j t c) (hθ : θ ≠ 0) (hT : 0 < T)
    (h0 : 0 ≤ c + sl v m j * θ * ((1 - 2 * ε) * T)) (h1 : 0 ≤ c + sl v m j * θ * T)
    (h2 : c + sl v m j * θ * ((1 - 2 * ε) * T) ≤ gp v α i j t + sl v i j * θ * ((1 - 2 * ε) * T))
    (h3 : c + sl v m j * θ * T ≤ gp v α i j t + sl v i j * θ * T)
    (h4 : 0 < (c + sl v m j * θ * ((1 - 2 * ε) * T)) + (c + sl v m j * θ * T))
    (h5 : (c + sl v m j * θ * ((1 - 2 * ε) * T)) + (c + sl v m j * θ * T) <
      (gp v α i j t + sl v i j * θ * ((1 - 2 * ε) * T)) + (gp v α i j t + sl v i j * θ * T))
    (h6 : gp v α i j t + sl v i j * θ * ((1 - 2 * ε) * T) ≤ 2)
    (h7 : gp v α i j t + sl v i j * θ * T ≤ 2) (hε1 : 2 * ε ≤ 1) : False := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 := sl_ne_zero hv hij
  set g := gp v α i j t with hg
  set q := sl v i j * θ with hq
  have hq0 : q ≠ 0 := mul_ne_zero hs0 hθ
  set s₁ := (1 - 2 * ε) * T with hs₁
  have hs₁0 : 0 ≤ s₁ := mul_nonneg (by linarith) hT.le
  have hlen : T - s₁ = 2 * ε * T := by rw [hs₁]; ring
  -- on this part of the interval the pair is not consecutive
  have key : ∀ s ∈ Ioo s₁ T, g + q * s ∈ {y | y ∈ Ioo 0 2 ∧ ¬Succ v α i j (jt v α y i j t)} := by
    intro s hs
    have a1 := pos_of_ends h0 h1 h4 hs
    have a2 := pos_of_ends (c := g - c) (q := q - sl v m j * θ) (s₁ := s₁) (s₂ := T)
      (by linarith) (by linarith) (by linarith) hs
    have a3 : 0 ≤ (2 - g) + (-q) * s := by
      rcases eq_or_ne ((2 - g + (-q) * s₁) + (2 - g + (-q) * T)) 0 with h | h
      · have b1 : 2 - g + (-q) * s₁ = 0 := by linarith
        have b2 : 2 - g + (-q) * T = 0 := by linarith
        have b3 : q * (T - s₁) = 0 := by linarith
        rcases mul_eq_zero.1 b3 with b4 | b4
        · exact absurd b4 hq0
        · linarith [hs.1, hs.2]
      · exact (pos_of_ends (by linarith) (by linarith)
          (lt_of_le_of_ne (by linarith) h.symm) hs).le
    have a4 : (g + q * s) < 2 := by
      by_contra h
      have b0 : g + q * s = 2 := by linarith
      have b1 : 0 ≤ q * (s - s₁) := by nlinarith
      have b2 : q * (T - s) ≤ 0 := by nlinarith
      rcases lt_or_gt_of_ne hq0 with b3 | b3
      · nlinarith [mul_pos_of_neg_of_neg b3 (sub_neg.2 hs.1)]
      · nlinarith [mul_pos b3 (sub_pos.2 hs.2)]
    refine ⟨⟨by linarith, a4⟩, fun hsucc => ?_⟩
    have e1 : jt v α (g + q * s) i j t = t + θ * s := by
      unfold jt; rw [← hg, hq]; field_simp; ring
    rw [e1] at hsucc
    have e2 : gp v α i j (t + θ * s) = g + q * s := by
      rw [gp_shift i j t (θ * s) (by rw [← mul_assoc]; linarith) (by rw [← mul_assoc]; linarith),
        ← mul_assoc]
    refine hsucc.false_of_lift' (hL.shift (θ * s)) (by rw [← mul_assoc]; exact a1) ?_
    rw [e2, ← mul_assoc]; linarith
  rcases lt_or_gt_of_ne hq0 with hneg | hpos
  · have hqT : 0 < -q * T := mul_pos (by linarith) hT
    have h8 := volume_le_of_not_bad hε hB (a := g + q * T) (b := g) (by linarith) (by linarith)
      le_rfl
    have h9 : Ioo (g + q * T) (g + q * s₁) ⊆
        Ioo (g + q * T) g ∩ {y | y ∈ Ioo 0 2 ∧ ¬Succ v α i j (jt v α y i j t)} := by
      intro y hy
      have e : g + q * ((y - g) / q) = y := by field_simp; ring
      have b1 : (y - g) / q ∈ Ioo s₁ T :=
        ⟨(lt_div_iff_of_neg hneg).2 (by linarith [hy.2]), (div_lt_iff_of_neg hneg).2
          (by linarith [hy.1])⟩
      have b2 := key _ b1
      rw [e] at b2
      exact ⟨⟨hy.1, by nlinarith [hy.2]⟩, b2⟩
    have h10 := (measure_mono h9).trans h8
    rw [Real.volume_Ioo, ofReal_le_ofReal_iff (by nlinarith)] at h10
    nlinarith
  · have hqT : 0 < q * T := mul_pos hpos hT
    have h8 := volume_le_of_not_bad hε hB (a := g) (b := g + q * T) (by linarith) le_rfl
      (by linarith)
    have h9 : Ioo (g + q * s₁) (g + q * T) ⊆
        Ioo g (g + q * T) ∩ {y | y ∈ Ioo 0 2 ∧ ¬Succ v α i j (jt v α y i j t)} := by
      intro y hy
      have e : g + q * ((y - g) / q) = y := by field_simp; ring
      have b1 : (y - g) / q ∈ Ioo s₁ T :=
        ⟨(lt_div_iff₀ hpos).2 (by linarith [hy.1]), (div_lt_iff₀ hpos).2 (by linarith [hy.2])⟩
      have b2 := key _ b1
      rw [e] at b2
      exact ⟨⟨by nlinarith [hy.1], hy.2⟩, b2⟩
    have h10 := (measure_mono h9).trans h8
    rw [Real.volume_Ioo, ofReal_le_ofReal_iff (by nlinarith)] at h10
    nlinarith

/-- The same with names for the four end values. -/
theorem not_blocked' (hv : Function.Injective v) (hk : 3 ≤ k) (hε : 0 < ε) (hε1 : 2 * ε ≤ 1)
    (hij : i ≠ j) (hB : ¬Bad v α ε i j t) {c θ T f₁ f₂ y₁ y₂ : ℝ} (hL : Lift v α m j t c)
    (hθ : θ ≠ 0) (hT : 0 < T) (e1 : c + sl v m j * θ * ((1 - 2 * ε) * T) = f₁)
    (e2 : c + sl v m j * θ * T = f₂) (e3 : gp v α i j t + sl v i j * θ * ((1 - 2 * ε) * T) = y₁)
    (e4 : gp v α i j t + sl v i j * θ * T = y₂) (h0 : 0 ≤ f₁) (h1 : 0 ≤ f₂) (h2 : f₁ ≤ y₁)
    (h3 : f₂ ≤ y₂) (h4 : 0 < f₁ + f₂) (h5 : f₁ + f₂ < y₁ + y₂) (h6 : y₁ ≤ 2) (h7 : y₂ ≤ 2) :
    False := by
  subst e1 e2 e3 e4
  exact not_blocked hv hk hε hij hB hL hθ hT h0 h1 h2 h3 h4 h5 h6 h7 hε1

/-! ### Reversal of time -/

theorem jt_reverse (y : ℝ) (i j : Fin k) (t : ℝ) :
    jt v (fun a => -α a) y j i t = -jt v α y i j (-t) := by
  unfold jt; rw [gp_reverse, sl_neg i j, div_neg]; ring

theorem bad_reverse : Bad v (fun a => -α a) ε j i t ↔ Bad v α ε i j (-t) := by
  simp only [Bad, gp_reverse, jt_reverse, succ_reverse, neg_neg]

end Paper2
