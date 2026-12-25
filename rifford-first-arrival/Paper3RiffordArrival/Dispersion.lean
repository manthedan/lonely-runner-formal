module

public import Paper3RiffordArrival.Losses
public import Paper3RiffordArrival.Arrival
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Paper3RiffordArrival.Barrier
import Paper3RiffordArrival.Cut
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Theorem 1.5: dispersion forces early arrival

The time is `Θ u` laps of the slowest runner, where `u ∈ [0, 1]` has density `φ`. First the initial
departure of all runners is removed; it costs little, because `φ` is small near `0`. Then the returns
of the runners faster than `(1 - δ) v₁ / Θ` are removed one after the other; the slower ones do not
return before `Θ`. The losses satisfy the pair inequality of Lemma 4.3, and by `loss_bound` their sum
stays below `1`, so good times of positive mass remain in `[0, Θ)`.

Corollary 1.6 is the case `m = ⌊k / 2⌋`, where `R² = 640000 (k + 1)⁶`, and the case `m = ⌊c k⌋`.
-/

public section
noncomputable section

namespace Paper3

open MeasureTheory Set

theorem cube_rpow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Equation (4.11): the mass of the initial departure, and the initial cut. -/
theorem initial_cut {δ η Θ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hη : 0 < η)
    (hΘ : Θ = min ((40 * δ ^ 2) ^ (1 / 3 : ℝ)) (32 * δ / η)) :
    ∃ c, 0 ≤ c ∧ c ≤ δ / Θ ∧ ∫ u in (0 : ℝ)..c, phi u ≤ δ / 2 ∧
      δ / 4 ≤ ∫ u in (0 : ℝ)..c, phi u ∧
      ∫ u in c..δ / Θ, phi u ≤ 20 * (η / 32) ^ 3 := by
  set X := (40 * δ ^ 2) ^ (1 / 3 : ℝ) with hX
  have hX3 : X ^ 3 = 40 * δ ^ 2 := cube_rpow (by positivity)
  have hX0 : 0 < X := by positivity
  have hΘ0 : 0 < Θ := by rw [hΘ]; exact lt_min hX0 (by positivity)
  have hx0 : 0 ≤ δ / Θ := by positivity
  have hii : ∀ a b, IntervalIntegrable phi volume a b := fun a b =>
    continuous_phi.intervalIntegrable a b
  have hcont : Continuous fun x => ∫ u in (0 : ℝ)..x, phi u :=
    intervalIntegral.continuous_primitive hii 0
  have hmono : ∀ x x', x ≤ x' → ∫ u in (0 : ℝ)..x, phi u ≤ ∫ u in (0 : ℝ)..x', phi u :=
    fun x x' h => by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 x) (hii x x')]
      linarith [intervalIntegral.integral_nonneg (μ := volume) h fun u _ => phi_nonneg u]
  -- the mass of the initial departure is more than `δ / 4`
  have hlow : δ / 4 ≤ ∫ u in (0 : ℝ)..δ / Θ, phi u := by
    set κ := δ / X with hκ
    have hκ0 : 0 < κ := by positivity
    have hκ3 : κ ^ 3 = δ / 40 := by rw [hκ, div_pow, hX3]; field_simp
    have hκ6 : κ ≤ 1 / 6 := by
      by_contra! h
      have := pow_lt_pow_left₀ h (by norm_num) (three_ne_zero)
      rw [hκ3] at this
      norm_num at this
      linarith
    refine le_trans ?_ (hmono κ _ (div_le_div_of_nonneg_left hδ.le hΘ0
      (by rw [hΘ]; exact min_le_left _ _)))
    have h := intervalIntegral.integral_mono_on hκ0.le
      (Continuous.intervalIntegrable (μ := volume) (u := fun u : ℝ => 60 * (5 / 6) ^ 3 * u ^ 2)
        (by fun_prop) 0 κ) (hii 0 κ) fun u hu => ?_
    · rw [intervalIntegral.integral_const_mul, integral_pow] at h
      norm_num at h
      rw [hκ3] at h
      linarith
    · rw [phi_eq hu.1 (by linarith [hu.2])]
      have : (5 / 6 : ℝ) ^ 3 ≤ (1 - u) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [hu.2]) 3
      nlinarith [sq_nonneg u]
  rcases le_total (∫ u in (0 : ℝ)..δ / Θ, phi u) (δ / 2) with h | h
  · refine ⟨δ / Θ, hx0, le_rfl, h, hlow, ?_⟩
    rw [intervalIntegral.integral_same]
    positivity
  · obtain ⟨c, hc, hc'⟩ := intermediate_value_Icc hx0 hcont.continuousOn
      (show δ / 2 ∈ Icc (∫ u in (0 : ℝ)..0, phi u) (∫ u in (0 : ℝ)..δ / Θ, phi u) from
        ⟨by rw [intervalIntegral.integral_same]; positivity, h⟩)
    dsimp only at hc'
    refine ⟨c, hc.1, hc.2, hc'.le, by linarith, ?_⟩
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hii 0 c) (hii c (δ / Θ))
    have h2 := integral_phi_le hx0
    rcases min_choice X (32 * δ / η) with h3 | h3
    · have : (δ / Θ) ^ 3 = δ / 40 := by
        rw [hΘ, h3, div_pow, hX3]; field_simp
      rw [this] at h2
      have : 0 ≤ 20 * (η / 32) ^ 3 := by positivity
      linarith
    · have : δ / Θ = η / 32 := by rw [hΘ, h3]; field_simp
      rw [this] at h1 h2 ⊢
      linarith

/-- The good times in `[0, Θ]`, in units of `Θ` laps of the slowest runner. -/
theorem measurableSet_good {k : ℕ} (v : Fin k → ℝ) (s : ℝ) :
    MeasurableSet {u : ℝ | IsGood v (s * u)} := by
  have h1 : MeasurableSet {u : ℝ | 0 < s * u} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have h2 : MeasurableSet {u : ℝ | Clear (1 / ((k : ℝ) + 1)) v (s * u)} := by
    simp only [Clear, ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_le continuous_const ?_).measurableSet
    exact continuous_norm.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop))
  exact h1.inter h2

section

variable {k : ℕ} [NeZero k] {v : Fin k → ℝ} {m : ℕ} {δ η R Θ : ℝ}

/-- The mass bound (4.10), in units of `Θ` laps. -/
theorem dispersion_mass_aux (hk : 7 ≤ k) (hv : IsSpeeds v) (hm : m ≤ k / 2)
    (hδ : δ = 1 / ((k : ℝ) + 1)) (hη : η = 1 - 2 * m * δ)
    (hR : R = 8 * (10 / δ) ^ 2 / max δ (η ^ 2 / 16))
    (hΘ : Θ = min ((40 * δ ^ 2) ^ (1 / 3 : ℝ)) (32 * δ / η))
    (hwin : ∀ a : ℝ, 0 < a →
      (Finset.univ.filter fun i => (1 - δ) * v 0 / Θ < v i ∧ a ≤ v i ∧ v i ≤ R ^ 2 * a).card ≤ m) :
    0 < Θ ∧ η ^ 3 / 2000 ≤ ∫ u in {u : ℝ | IsGood v (Θ / v 0 * u)}, phi u := by
  classical
  have hk0 : 0 < k := by omega
  have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδk : δ * (k + 1) = 1 := by rw [hδ]; field_simp
  have hδ8 : δ ≤ 1 / 8 := by rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hmk : 2 * (m : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * m ≤ k)
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hδη : δ ≤ η := by rw [hη]; nlinarith
  have hη1 : η ≤ 1 := by rw [hη]; nlinarith
  have hη0 : 0 < η := by linarith
  have hM0 : 0 < max δ (η ^ 2 / 16) := lt_max_of_lt_left hδ0
  have hR0 : 0 < R := by rw [hR]; positivity
  have hX3 : ((40 * δ ^ 2) ^ (1 / 3 : ℝ)) ^ 3 = 40 * δ ^ 2 := cube_rpow (by positivity)
  have hΘ0 : 0 < Θ := by rw [hΘ]; exact lt_min (by positivity) (by positivity)
  have hΘ1 : Θ < 1 - δ := by
    by_contra! h
    have h1 : 7 / 8 ≤ (40 * δ ^ 2) ^ (1 / 3 : ℝ) := by
      have := hΘ ▸ min_le_left ((40 * δ ^ 2) ^ (1 / 3 : ℝ)) (32 * δ / η)
      linarith
    have h2 := pow_le_pow_left₀ (by norm_num) h1 3
    rw [hX3] at h2
    norm_num at h2
    nlinarith
  refine ⟨hΘ0, ?_⟩
  obtain ⟨c, hc0, hcΘ, hc1, hc2, hc3⟩ := initial_cut hδ0 hδ8 hη0 hΘ
  have hv0 := hv.1
  -- normalized speeds, scales and budgets
  set a₀ := (1 - δ) / Θ with ha₀
  have ha₀1 : 1 < a₀ := (one_lt_div hΘ0).mpr hΘ1
  set w : ℕ → ℝ := fun i => if h : i < k then v ⟨i, h⟩ / v 0 else 0 with hw
  have hwi : ∀ i : Fin k, w i = v i / v 0 := fun i => by simp [hw]
  have hw0 : w 0 = 1 := by rw [show (0 : ℕ) = ((0 : Fin k) : ℕ) by simp, hwi, div_self hv0.ne']
  have hwmono : ∀ i j, i ≤ j → j < k → w i ≤ w j := fun i j hij hj => by
    have h1 := div_le_div_of_nonneg_right (hv.2.monotone
      (show (⟨i, by omega⟩ : Fin k) ≤ ⟨j, hj⟩ from hij)) hv0.le
    rwa [← hwi, ← hwi] at h1
  set a : ℕ → ℝ := fun i => max a₀ (w i) with ha
  set y : ℕ → ℝ := fun i => if a₀ < w i then a i * Θ else 0 with hy
  set b : ℕ → ℝ := fun i => if i = 0 then δ / 2 else if a₀ < w i then 2 * δ else 0 with hb
  have ha0 : a 0 = a₀ := by simp only [ha, hw0]; exact max_eq_left ha₀1.le
  have hapos : ∀ i, 0 < a i := fun i => lt_max_of_lt_left (by linarith)
  have hamono : ∀ i j, i ≤ j → j < k → a i ≤ a j := fun i j hij hj =>
    max_le_max le_rfl (hwmono i j hij hj)
  have hy0 : ∀ i, 0 ≤ y i := fun i => by
    simp only [hy]; split_ifs; exacts [(mul_pos (hapos i) hΘ0).le, le_rfl]
  have hya : ∀ i, y i ≤ a i * Θ := fun i => by
    simp only [hy]; split_ifs; exacts [le_rfl, (mul_pos (hapos i) hΘ0).le]
  have hb0 : ∀ i, 0 ≤ b i := fun i => by simp only [hb]; split_ifs <;> positivity
  have hH : 10 / δ * δ = 10 := by field_simp
  -- the pair inequality
  have hpair : ∀ i < k, loss δ c y i ≤ b i * (1 - ∑ j ∈ Finset.range i,
      (1 - min 1 (10 / δ * (a j / a i))) * loss δ c y j) := by
    intro i hi
    rcases i with _ | i
    · simpa [hb, loss] using hc1
    by_cases hf : a₀ < w (i + 1)
    · have h1 : b (i + 1) = 2 * δ := by simp [hb, hf]
      rw [h1]
      exact loss_pair hδ0 hδ8 hc0 hΘ0 hH (fun i _ => hapos i) hamono
        (by rw [ha0, ha₀, div_mul_cancel₀ _ hΘ0.ne']) hy0 (fun j _ => hya j) hc2 hi
        (by simp [hy, hf])
    · have h1 : b (i + 1) = 0 := by simp [hb, hf]
      have h2 : y (i + 1) = 0 := by simp [hy, hf]
      rw [h1, zero_mul, loss, h2, hits_zero (by linarith)]
      simp
  have htot : ∑ i ∈ Finset.range k, b i ≤ 2 * (1 - δ) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have h1 : ∑ i ∈ Finset.range k', b (i + 1) ≤ ∑ _i ∈ Finset.range k', 2 * δ :=
      Finset.sum_le_sum fun i _ => by
        simp only [hb, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
        split_ifs <;> linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2 : b 0 = δ / 2 := by simp [hb]
    push_cast at hδk
    linarith
  have hwin' : ∀ s, 0 < s → ∑ i ∈ Finset.range k with s ≤ a i ∧ a i ≤ R ^ 2 * s, b i ≤
      1 - η / 2 := by
    intro s hs
    rw [Finset.sum_filter, Finset.sum_range (fun i => if s ≤ a i ∧ a i ≤ R ^ 2 * s then b i else 0)]
    have h1 : ∀ i : Fin k, (if s ≤ a i ∧ a i ≤ R ^ 2 * s then b i else 0) ≤
        (if i = 0 then δ / 2 else 0) + (if (1 - δ) * v 0 / Θ < v i ∧ s * v 0 ≤ v i ∧
          v i ≤ R ^ 2 * (s * v 0) then 2 * δ else 0) := by
      intro i
      have h0 : (0 : ℝ) ≤ if (1 - δ) * v 0 / Θ < v i ∧ s * v 0 ≤ v i ∧
          v i ≤ R ^ 2 * (s * v 0) then 2 * δ else 0 := by split_ifs <;> positivity
      by_cases hi : i = 0
      · have h2 : b i = δ / 2 := by simp [hb, hi]
        rw [ite_eq_left hi, h2]
        split_ifs at h0 ⊢ <;> linarith
      · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext (by simpa using h))
        rw [ite_eq_right hi, zero_add]
        by_cases hf : a₀ < w i
        · have e1 : a i = v i / v 0 := by rw [← hwi]; exact max_eq_right hf.le
          have e2 : (1 - δ) * v 0 / Θ < v i := by
            rw [hwi, ha₀, lt_div_iff₀ hv0] at hf
            calc _ = (1 - δ) / Θ * v 0 := by ring
              _ < _ := hf
          have e3 : b i = 2 * δ := by simp [hb, hf, hi']
          have e4 : (s ≤ a i ∧ a i ≤ R ^ 2 * s) ↔ ((1 - δ) * v 0 / Θ < v i ∧ s * v 0 ≤ v i ∧
              v i ≤ R ^ 2 * (s * v 0)) := by
            rw [e1, le_div_iff₀ hv0, div_le_iff₀ hv0, mul_assoc]
            tauto
          simp only [e3, e4, le_refl]
        · have e3 : b i = 0 := by simp [hb, hf, hi']
          simp only [e3, ite_self]
          exact h0
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin k), ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    have h2 : ((Finset.univ.filter fun i => (1 - δ) * v 0 / Θ < v i ∧ s * v 0 ≤ v i ∧
        v i ≤ R ^ 2 * (s * v 0)).card : ℝ) ≤ m := by
      exact_mod_cast hwin (s * v 0) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * δ by positivity)
    simp only [Finset.mem_univ, ite_true]
    linarith
  have hmain := loss_bound hk0 hδ0 hδ8 hδη hη1 hH hR0
    (by rw [hR, div_mul_cancel₀ _ hM0.ne']) (fun i _ => hapos i) hamono (fun i _ => hb0 i)
    (fun i _ => loss_nonneg hc0 i) hpair htot hwin'
  -- the surviving density lives on the good times, up to the rest of the initial departure
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hmass := integral_remaining (c := c) hδ0 (by linarith) hy0 k'
  rw [← hk'] at hmass
  rw [← hmass] at hmain
  set G : Set ℝ := {u : ℝ | IsGood v (Θ / v 0 * u)} with hG
  have hle : ∀ u, remaining δ c y k' u ≤
      G.indicator phi u + (Icc c (δ / Θ)).indicator phi u := by
    intro u
    have hp1 : 0 ≤ G.indicator phi u := indicator_nonneg (fun u _ => phi_nonneg u) u
    have hp2 : 0 ≤ (Icc c (δ / Θ)).indicator phi u := indicator_nonneg (fun u _ => phi_nonneg u) u
    have hle := remaining_le_phi (δ := δ) (c := c) (y := y) k' u
    by_cases h0 : remaining δ c y k' u = 0
    · rw [h0]; positivity
    obtain ⟨hcu, hu⟩ := of_remaining_ne_zero h0
    rcases le_or_gt u (δ / Θ) with h1 | h1
    · rw [indicator_of_mem (show u ∈ Icc c (δ / Θ) from ⟨hcu, h1⟩)]
      linarith
    have hu0 : 0 < u := lt_of_le_of_lt (by positivity) h1
    have hu1 : u < 1 := by
      by_contra! h
      rw [phi_of_one_le h] at hle
      exact h0 (le_antisymm hle (remaining_nonneg _ _))
    rw [div_lt_iff₀ hΘ0] at h1
    have hgood : u ∈ G := by
      refine ⟨by positivity, fun i => ?_⟩
      rw [← hδ]
      have e : v i * (Θ / v 0 * u) = w i * Θ * u := by rw [hwi]; ring
      have hwi1 : 1 ≤ w i := by rw [← hw0]; exact hwmono 0 i (Nat.zero_le _) i.2
      have h2 : δ ≤ w i * Θ * u := by
        have : 0 ≤ Θ * u := by positivity
        nlinarith
      rw [e]
      by_cases hf : a₀ < w i
      · have e1 : y i = w i * Θ := by
          simp only [hy, hf, ite_true, ha, max_eq_right hf.le]
        have hi0 : (i : ℕ) ≠ 0 := fun h => by
          rw [h, hw0] at hf
          linarith
        have h3 := hu (i - 1) (by have := i.2; omega)
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0), e1] at h3
        exact le_norm_of_notMem_hits h2 h3
      · refine le_norm_coe 0 (by simpa using h2) ?_
        have h3 : w i * Θ ≤ 1 - δ := by
          rw [← le_div_iff₀ hΘ0]
          exact not_lt.mp hf
        have h4 : w i * Θ * u ≤ w i * Θ := mul_le_of_le_one_right (by positivity) hu1.le
        push_cast
        linarith
    rw [indicator_of_mem hgood]
    linarith
  have hGm : MeasurableSet G := measurableSet_good v _
  have h1 := integral_mono (rise_remaining hδ0 (by linarith) hy0 k').integrable
    ((integrable_phi.indicator hGm).add (integrable_phi.indicator measurableSet_Icc)) hle
  simp only [Pi.add_apply] at h1
  rw [integral_add (integrable_phi.indicator hGm) (integrable_phi.indicator measurableSet_Icc),
    integral_indicator hGm, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hcΘ] at h1
  have h2 : 0 ≤ η ^ 3 := by positivity
  have h3 : (η / 32) ^ 3 = η ^ 3 / 32768 := by rw [div_pow]; norm_num
  rw [h3] at hc3
  linarith

/-- Equation (4.10): under the density `φ(x / Θ) / Θ` on `[0, Θ]`, the good times `x`, in laps of the
slowest runner, have mass at least `η³ / 2000`. -/
theorem dispersion_mass (hk : 7 ≤ k) (hv : IsSpeeds v) (hm : m ≤ k / 2)
    (hδ : δ = 1 / ((k : ℝ) + 1)) (hη : η = 1 - 2 * m * δ)
    (hR : R = 8 * (10 / δ) ^ 2 / max δ (η ^ 2 / 16))
    (hΘ : Θ = min ((40 * δ ^ 2) ^ (1 / 3 : ℝ)) (32 * δ / η))
    (hwin : ∀ a : ℝ, 0 < a →
      (Finset.univ.filter fun i => (1 - δ) * v 0 / Θ < v i ∧ a ≤ v i ∧ v i ≤ R ^ 2 * a).card ≤ m) :
    η ^ 3 / 2000 ≤ ∫ x in arrivals v ∩ Icc 0 Θ, phi (x / Θ) / Θ := by
  classical
  obtain ⟨hΘ0, h⟩ := dispersion_mass_aux hk hv hm hδ hη hR hΘ hwin
  refine h.trans_eq ?_
  have hv0 := hv.1
  have hG := measurableSet_good v (Θ / v 0)
  have hA : MeasurableSet (arrivals v ∩ Icc 0 Θ) := (isClosed_arrivals hv0).measurableSet.inter
    measurableSet_Icc
  have h1 := Measure.integral_comp_div
    ({u : ℝ | IsGood v (Θ / v 0 * u)}.indicator phi) Θ
  rw [abs_of_pos hΘ0, smul_eq_mul, integral_indicator hG] at h1
  rw [← integral_indicator hA]
  have h2 : ∀ x, (arrivals v ∩ Icc 0 Θ).indicator (fun x => phi (x / Θ) / Θ) x =
      {u : ℝ | IsGood v (Θ / v 0 * u)}.indicator phi (x / Θ) / Θ := by
    intro x
    have e : x ∈ arrivals v ↔ x / Θ ∈ {u : ℝ | IsGood v (Θ / v 0 * u)} := by
      have e1 : Θ / v 0 * (x / Θ) = x / v 0 := by field_simp
      have e2 : x / Θ ∈ {u : ℝ | IsGood v (Θ / v 0 * u)} ↔ IsGood v (x / v 0) := by
        rw [mem_ofPred_eq, e1]
      rw [e2]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rwa [mul_div_cancel_left₀ _ hv0.ne']
      · exact fun h => ⟨_, h, by field_simp⟩
    by_cases hx : x ∈ Icc 0 Θ
    · simp only [indicator_apply, mem_inter_iff, hx, and_true, e]
      split_ifs <;> simp
    · have h3 : phi (x / Θ) = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        exact hx.elim (fun h => phi_of_nonpos (div_nonpos_of_nonpos_of_nonneg h.le hΘ0.le))
          fun h => phi_of_one_le ((one_le_div hΘ0).mpr h.le)
      simp only [indicator_apply, h3, zero_div, ite_self]
  simp_rw [h2]
  rw [integral_div, h1, mul_div_cancel_left₀ _ hΘ0.ne']

/-- **Theorem 1.5 (dispersion).** If every window of ratio `R²` contains at most `m ≤ k / 2` of the
speeds larger than `(1 - δ) v₁ / Θ`, then `τ(v) < Θ`. -/
theorem dispersion (hk : 7 ≤ k) (hv : IsSpeeds v) (hm : m ≤ k / 2)
    (hδ : δ = 1 / ((k : ℝ) + 1)) (hη : η = 1 - 2 * m * δ)
    (hR : R = 8 * (10 / δ) ^ 2 / max δ (η ^ 2 / 16))
    (hΘ : Θ = min ((40 * δ ^ 2) ^ (1 / 3 : ℝ)) (32 * δ / η))
    (hwin : ∀ a : ℝ, 0 < a →
      (Finset.univ.filter fun i => (1 - δ) * v 0 / Θ < v i ∧ a ≤ v i ∧ v i ≤ R ^ 2 * a).card ≤ m) :
    tau v < (Θ : EReal) := by
  obtain ⟨hΘ0, h⟩ := dispersion_mass_aux hk hv hm hδ hη hR hΘ hwin
  have hη0 : 0 < η := by
    have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
    have hmk : 2 * (m : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * m ≤ k)
    have h1 : 0 < δ := by rw [hδ]; positivity
    have h2 : δ * (k + 1) = 1 := by rw [hδ]; field_simp
    rw [hη]
    nlinarith
  obtain ⟨u, hu, hu'⟩ : ∃ u, IsGood v (Θ / v 0 * u) ∧ phi u ≠ 0 := by
    by_contra! hne
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun u hu => hne u hu)] at h
    have : 0 < η ^ 3 := by positivity
    linarith
  have hu1 : u < 1 := by
    by_contra! h1
    exact hu' (phi_of_one_le h1)
  refine lt_of_le_of_lt (iInf₂_le (v 0 * (Θ / v 0 * u)) ⟨_, hu, rfl⟩) ?_
  rw [EReal.coe_lt_coe_iff, ← mul_assoc, mul_div_cancel₀ _ hv.1.ne']
  exact mul_lt_of_lt_one_right hΘ0 hu1

end

/-! ### Corollary 1.6 -/

variable {k : ℕ} [NeZero k] {v : Fin k → ℝ}

/-- **Corollary 1.6(i).** Delay to `(40 / (k + 1)²)^(1/3)` laps forces a strict majority of the speeds
into one window of ratio `640000 (k + 1)⁶`. -/
theorem late_majority (hk : 7 ≤ k) (hv : IsSpeeds v)
    (h : (((40 / ((k : ℝ) + 1) ^ 2) ^ (1 / 3 : ℝ) : ℝ) : EReal) ≤ tau v) :
    ∃ a : ℝ, 0 < a ∧ k < 2 * (Finset.univ.filter fun i =>
      (1 - 1 / ((k : ℝ) + 1)) * v 0 / (40 / ((k : ℝ) + 1) ^ 2) ^ (1 / 3 : ℝ) < v i ∧
        a ≤ v i ∧ v i ≤ 640000 * ((k : ℝ) + 1) ^ 6 * a).card := by
  by_contra! hne
  have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδk : δ * (k + 1) = 1 := by rw [hδ]; field_simp
  have hδ8 : δ ≤ 1 / 8 := by rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hX : 40 / ((k : ℝ) + 1) ^ 2 = 40 * δ ^ 2 := by rw [hδ]; field_simp
  rw [hX] at h hne
  obtain ⟨η, hη⟩ : ∃ η, η = 1 - 2 * ((k / 2 : ℕ) : ℝ) * δ := ⟨_, rfl⟩
  have hm1 : 2 * ((k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
  have hm2 : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : k ≤ 2 * (k / 2) + 1)
  have hη1 : δ ≤ η := by rw [hη]; nlinarith
  have hη2 : η ≤ 2 * δ := by rw [hη]; nlinarith
  have hmax : max δ (η ^ 2 / 16) = δ := max_eq_left (by nlinarith)
  have hmin : min ((40 * δ ^ 2) ^ (1 / 3 : ℝ)) (32 * δ / η) = (40 * δ ^ 2) ^ (1 / 3 : ℝ) := by
    refine min_eq_left (le_trans (b := 1) ?_ ?_)
    · exact Real.rpow_le_one (by positivity) (by nlinarith) (by norm_num)
    · rw [one_le_div (by linarith)]; linarith
  refine absurd h (not_le.mpr (dispersion hk hv le_rfl hδ hη rfl hmin.symm fun a ha => ?_))
  have h1 := hne a ha
  have hR : (8 * (10 / δ) ^ 2 / max δ (η ^ 2 / 16)) ^ 2 = 640000 * ((k : ℝ) + 1) ^ 6 := by
    have : 1 / δ = (k : ℝ) + 1 := by rw [hδ, one_div_one_div]
    rw [hmax, ← this]
    field_simp
    norm_num
  rw [hR, hδ, Nat.le_div_iff_mul_le (by norm_num), mul_comm]
  rw [hδ] at h1
  exact h1

/-- **Corollary 1.6(ii).** If every window of ratio `C_c (k + 1)⁴` contains at most `c k` speeds, for a
constant `c < 1 / 2`, then `τ(v) < 32 / ((1 - 2 c) (k + 1))`. -/
theorem early_of_dispersed {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 2) (hk : 7 ≤ k) (hv : IsSpeeds v)
    (h : ∀ a : ℝ, 0 < a → ((Finset.univ.filter fun i =>
      a ≤ v i ∧ v i ≤ 12800 ^ 2 / (1 - 2 * c) ^ 4 * ((k : ℝ) + 1) ^ 4 * a).card : ℝ) ≤ c * k) :
    tau v < ((32 / ((1 - 2 * c) * ((k : ℝ) + 1)) : ℝ) : EReal) := by
  have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδk : δ * (k + 1) = 1 := by rw [hδ]; field_simp
  have hck : 0 ≤ c * k := by positivity
  have hm1 := Nat.floor_le hck
  have hm : ⌊c * k⌋₊ ≤ k / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : (⌊c * k⌋₊ : ℝ) * 2 ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨η, hη⟩ : ∃ η, η = 1 - 2 * (⌊c * k⌋₊ : ℝ) * δ := ⟨_, rfl⟩
  have hc0 : 0 < 1 - 2 * c := by linarith
  have hη1 : 1 - 2 * c < η := by
    have : (⌊c * k⌋₊ : ℝ) * δ ≤ c * k * δ := by gcongr
    have : c * (δ * k) < c * 1 := by gcongr; linarith
    rw [hη]
    linarith
  have hη0 : 0 < η := by linarith
  refine (dispersion hk hv hm hδ hη rfl rfl fun a ha => ?_).trans_le ?_
  · have h1 := Nat.le_floor (h a ha)
    refine (Finset.card_le_card ?_).trans h1
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, hi.2.2.1, hi.2.2.2.trans (mul_le_mul_of_nonneg_right ?_ ha.le)⟩
    have h2 : 8 * (10 / δ) ^ 2 / max δ (η ^ 2 / 16) ≤
        12800 / (1 - 2 * c) ^ 2 * ((k : ℝ) + 1) ^ 2 := by
      have e : 1 / δ = (k : ℝ) + 1 := by rw [hδ, one_div_one_div]
      calc 8 * (10 / δ) ^ 2 / max δ (η ^ 2 / 16) ≤ 8 * (10 / δ) ^ 2 / (η ^ 2 / 16) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right _ _)
        _ = 12800 / η ^ 2 * (1 / δ) ^ 2 := by field_simp; norm_num
        _ ≤ 12800 / (1 - 2 * c) ^ 2 * (1 / δ) ^ 2 := by gcongr
        _ = _ := by rw [e]
    calc _ ≤ (12800 / (1 - 2 * c) ^ 2 * ((k : ℝ) + 1) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
      _ = _ := by field_simp
  · rw [EReal.coe_le_coe_iff]
    refine (min_le_right _ _).trans ?_
    calc 32 * δ / η ≤ 32 * δ / (1 - 2 * c) := by gcongr
      _ = _ := by rw [hδ]; field_simp

end Paper3
