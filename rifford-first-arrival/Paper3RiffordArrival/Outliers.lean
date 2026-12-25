module

public import Paper3RiffordArrival.Arrival
public import Paper3RiffordArrival.LogLength
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Theorem 1.8: few outliers

Let `B = (1 + 2 / k) ^ m ≤ 2 + 1 / k`, and let the `k - m` slowest runners have speeds at most
`(k / B) v₁`. They are good throughout `[1, B]`, where time is measured in units of `1 / (k + 1)` laps
of the slowest runner. By Lemma 4.10 each of the `m` other runners blocks a set of logarithmic length
at most `log (1 + 2 / k)`, so together they could block `[1, B)` only without any overlap. But the
visit that contains `1` ends inside the window, and the open visit that covers its end overlaps it.
Hence `τ(v) < B / (k + 1)`.

The outliers `(k + 2) / z ^ e`, `1 ≤ e ≤ m`, with `z` close to `1 + 2 / k`, show that the bound is the
supremum. They are rational, and `τ` is invariant under scaling, so integer speeds give the same.
-/

public section
noncomputable section

namespace Paper3

open MeasureTheory Set

/-! ### The upper bound -/

/-- If `f ≥ c / s` on `(a, b)`, then `∫ f` is at least `c` times the logarithmic length. -/
private theorem mul_log_le_integral {f : ℝ → ℝ} {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ s ∈ Ioo a b, c * s⁻¹ ≤ f s) :
    c * Real.log (b / a) ≤ ∫ s in a..b, f s := by
  have hb := ha.trans_le hab
  rw [← integral_inv_of_pos ha hb, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hab
    ((intervalIntegrable_inv' ha hb).const_mul c) hf h

/-- If finitely many runners cover `[1, B)` and none of their visits is longer than the window, the
logarithmic lengths of their returns in the window add up to more than `log B`. -/
theorem log_lt_sum_of_cover {ι : Type*} {O : Finset ι} {y : ι → ℝ} {δ B : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 2) (hy : ∀ i ∈ O, 0 < y i) (hB : (1 + δ) / (1 - δ) ≤ B)
    (hcov : ∀ s ∈ Ico 1 B, ∃ i ∈ O, s ∈ hits δ (y i)) :
    Real.log B < ∑ i ∈ O, ∫ s in (1 : ℝ)..B, logHits δ (y i) s := by
  classical
  have h1δ : 0 < 1 - δ := by linarith
  have hR1 : 1 < (1 + δ) / (1 - δ) := by rw [lt_div_iff₀ h1δ]; linarith
  -- the visit that contains `1`, and its end `q`
  obtain ⟨i, hi, j, hj, hj1⟩ := hcov 1 ⟨le_rfl, hR1.trans_le hB⟩
  have hyi := hy i hi
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [mul_one, abs_lt] at hj1
  obtain ⟨q, hq⟩ : ∃ q, q = (j + δ) / y i := ⟨_, rfl⟩
  have hyq : y i * q = j + δ := by rw [hq]; field_simp
  have hq1 : 1 < q := by rw [hq, lt_div_iff₀ hyi]; linarith
  have hqB : q < B := by
    refine lt_of_lt_of_le ?_ hB
    rw [hq, div_lt_div_iff₀ hyi h1δ]
    nlinarith
  -- another runner covers `q`
  obtain ⟨i', hi', hqi'⟩ := hcov q ⟨hq1.le, hqB⟩
  have hne : i' ≠ i := by
    rintro rfl
    obtain ⟨n, -, hn⟩ := hqi'
    rw [hyq, abs_lt] at hn
    have h1 : (j : ℝ) < n := by linarith
    have h2 : (n : ℝ) < (j + 1 : ℤ) := by push_cast; linarith
    have h1 : j < n := by exact_mod_cast h1
    have h2 : n < j + 1 := by exact_mod_cast h2
    omega
  have hopen : IsOpen (hits δ (y i')) :=
    (isOpen_hits_prod δ).preimage (by fun_prop : Continuous fun u : ℝ => (u, y i'))
  obtain ⟨p', hp', hp'q⟩ := exists_Ioc_subset_of_mem_nhds (hopen.mem_nhds hqi') ⟨1, hq1⟩
  obtain ⟨p, hp⟩ : ∃ p, p = max 1 p' := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := hp ▸ le_max_left _ _
  have hpq : p < q := hp ▸ max_lt hq1 hp'
  have hpp : p' ≤ p := hp ▸ le_max_right _ _
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hB0 : 0 < B := by linarith
  have hint : ∀ {a b : ℝ}, 0 < a → 0 < b →
      IntervalIntegrable (fun s => ∑ i ∈ O, logHits δ (y i) s) volume a b := fun ha hb => by
    have h := IntervalIntegrable.sum O (μ := volume) fun i _ =>
      intervalIntegrable_logHits (δ := δ) (y := y i) ha hb
    rwa [Finset.sum_fn] at h
  have hone : ∀ s ∈ Ico 1 B, 1 * s⁻¹ ≤ ∑ i ∈ O, logHits δ (y i) s := by
    intro s hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    obtain ⟨n, hn, hsn⟩ := hcov s hs
    refine le_trans (le_of_eq ?_)
      (Finset.single_le_sum (fun i _ => logHits_nonneg (δ := δ) (y := y i) hs0) hn)
    rw [one_mul, logHits, indicator_of_mem hsn]
  have htwo : ∀ s ∈ Ioo p q, 2 * s⁻¹ ≤ ∑ i ∈ O, logHits δ (y i) s := by
    intro s hs
    have hs1 : 1 < s := hp1.trans_lt hs.1
    have hs0 : 0 ≤ s := by linarith
    have h1 : s ∈ hits δ (y i) := by
      refine ⟨j, hj, abs_lt.mpr ⟨?_, ?_⟩⟩
      · nlinarith
      · nlinarith [mul_lt_mul_of_pos_left hs.2 hyi]
    have h2 : s ∈ hits δ (y i') := hp'q ⟨hpp.trans_lt hs.1, hs.2.le⟩
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (show {i, i'} ⊆ O from Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hi'))
      fun i _ _ => logHits_nonneg (δ := δ) (y := y i) hs0)
    rw [Finset.sum_pair hne.symm, logHits, logHits, indicator_of_mem h1, indicator_of_mem h2,
      two_mul]
  have e1 := mul_log_le_integral one_pos hp1 (hint one_pos hp0)
    fun s hs => hone s ⟨hs.1.le, hs.2.trans (hpq.trans hqB)⟩
  have e2 := mul_log_le_integral hp0 hpq.le (hint hp0 hq0) htwo
  have e3 := mul_log_le_integral hq0 hqB.le (hint hq0 hB0)
    fun s hs => hone s ⟨(hq1.trans hs.1).le, hs.2⟩
  rw [← intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_logHits one_pos hB0,
    ← intervalIntegral.integral_add_adjacent_intervals (hint one_pos hq0) (hint hq0 hB0),
    ← intervalIntegral.integral_add_adjacent_intervals (hint one_pos hp0) (hint hp0 hq0)]
  rw [Real.log_div hp0.ne' one_ne_zero, Real.log_one] at e1
  rw [Real.log_div hq0.ne' hp0.ne'] at e2
  rw [Real.log_div hB0.ne' hq0.ne'] at e3
  have := Real.log_lt_log hp0 hpq
  linarith

variable {k m : ℕ} [NeZero k]

omit [NeZero k] in
private theorem gap_ratio (hk : 0 < k) :
    (1 + 1 / ((k : ℝ) + 1)) / (1 - 1 / ((k : ℝ) + 1)) = 1 + 2 / k ∧
      (2 - 1 / ((k : ℝ) + 1)) / (1 - 1 / ((k : ℝ) + 1)) = 2 + 1 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have : 1 - 1 / ((k : ℝ) + 1) = k / (k + 1) := by field_simp; ring
  rw [this]
  constructor <;> field_simp <;> ring

/-- **Theorem 1.8, the upper bound.** If `B = (1 + 2 / k) ^ m ≤ 2 + 1 / k` and all but the `m` fastest
runners have speeds at most `(k / B) v₁`, then `τ(v) < B / (k + 1)`. -/
theorem tau_lt_of_outliers {v : Fin k → ℝ} (hv : IsSpeeds v) (hm : 1 ≤ m) (hmk : m < k)
    (hB : (1 + 2 / (k : ℝ)) ^ m ≤ 2 + 1 / k)
    (hslow : v ⟨k - m - 1, by omega⟩ ≤ k / (1 + 2 / (k : ℝ)) ^ m * v 0) :
    tau v < (((1 + 2 / (k : ℝ)) ^ m / (k + 1) : ℝ) : EReal) := by
  classical
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hv0 := hv.1
  obtain ⟨hR, hL⟩ := gap_ratio (k := k) (by omega)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = (1 + 2 / (k : ℝ)) ^ m := ⟨_, rfl⟩
  rw [← hδ] at hR hL
  rw [← hBdef] at hB hslow ⊢
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδk : δ * (k + 1) = 1 := by rw [hδ]; field_simp
  have hδ2 : δ ≤ 1 / 2 := by nlinarith
  have hR1 : 1 ≤ 1 + 2 / (k : ℝ) := le_add_of_nonneg_right (by positivity)
  have hRB : 1 + 2 / (k : ℝ) ≤ B := hBdef ▸ le_self_pow₀ hR1 (by omega)
  have hB1 : 1 ≤ B := hR1.trans hRB
  have hB0 : 0 < B := by linarith
  by_contra! hlate
  -- the outliers cover the window
  have hcov : ∀ s ∈ Ico 1 B, ∃ i ∈ Finset.univ.filter fun i : Fin k => k - m ≤ (i : ℕ),
      s ∈ hits δ (v i / v 0 * δ) := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    by_contra! hno
    have hgood : IsGood v (s * δ / v 0) := by
      refine ⟨by positivity, fun i => ?_⟩
      rw [← hδ]
      have e : v i * (s * δ / v 0) = v i / v 0 * δ * s := by ring
      have hwi : 1 ≤ v i / v 0 := by
        rw [one_le_div hv0]
        exact hv.2.monotone (Fin.zero_le i)
      have h1 : δ ≤ v i / v 0 * δ * s := by
        have : 1 ≤ v i / v 0 * s := by nlinarith [hs.1]
        nlinarith
      rw [e]
      by_cases hi : k - m ≤ (i : ℕ)
      · exact le_norm_of_notMem_hits h1 (hno i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      · refine le_norm_coe 0 (by simpa using h1) ?_
        have h2 : v i ≤ k / B * v 0 := (hv.2.monotone (Fin.mk_le_mk.mpr (by omega) :
          i ≤ ⟨k - m - 1, by omega⟩)).trans hslow
        have h3 : v i / v 0 ≤ k / B := by rwa [div_le_iff₀ hv0]
        calc v i / v 0 * δ * s ≤ k / B * δ * B := by gcongr; exact hs.2.le
          _ = k * δ := by field_simp
          _ = _ := by push_cast; linarith
    have h1 : ((B / (k + 1) : ℝ) : EReal) ≤ ((v 0 * (s * δ / v 0) : ℝ) : EReal) :=
      hlate.trans (iInf₂_le _ ⟨_, hgood, rfl⟩)
    rw [EReal.coe_le_coe_iff, mul_div_cancel₀ _ hv0.ne', hδ, mul_one_div] at h1
    have : 0 < (k : ℝ) + 1 := by positivity
    exact absurd ((div_le_div_iff_of_pos_right this).mp h1) (not_le.mpr hs.2)
  have hy : ∀ i ∈ Finset.univ.filter fun i : Fin k => k - m ≤ (i : ℕ), 0 < v i / v 0 * δ :=
    fun i _ => mul_pos (div_pos (hv0.trans_le (hv.2.monotone (Fin.zero_le i))) hv0) hδ0
  have h1 := log_lt_sum_of_cover hδ0 hδ2 hy (hR.trans_le hRB) hcov
  have h2 : ∀ i ∈ Finset.univ.filter fun i : Fin k => k - m ≤ (i : ℕ),
      ∫ s in (1 : ℝ)..B, logHits δ (v i / v 0 * δ) s ≤ Real.log (1 + 2 / k) := by
    intro i hi
    have := log_length_le hδ0 hδ2 (hy i hi) one_pos hB1 (hB.trans_eq hL.symm)
    rwa [mul_one, hR] at this
  have h3 := h1.trans_le (Finset.sum_le_card_nsmul _ _ _ h2)
  have hcard : (Finset.univ.filter fun i : Fin k => k - m ≤ (i : ℕ)).card = m := by
    have h4 := Fin.card_filter_val_lt (n := k) (m := k - m)
    have h5 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun i : Fin k => (i : ℕ) < k - m)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin] at h5
    omega
  rw [hcard, nsmul_eq_mul, hBdef, Real.log_pow] at h3
  exact lt_irrefl _ h3

/-! ### The lower bound -/

/-- The speeds that delay the arrival: a slow block in `[1, k / B)` and the outliers
`(k + 2) / z ^ m < … < (k + 2) / z`. -/
@[expose] def outlierSpeeds (k m : ℕ) (z : ℚ) (i : Fin k) : ℚ :=
  if (i : ℕ) < k - m then 1 + (k / (1 + 2 / k) ^ m - 1) * (i / k) else (k + 2) / z ^ (k - i)

theorem outlierSpeeds_zero (hmk : m < k) (z : ℚ) : outlierSpeeds k m z 0 = 1 := by
  rw [outlierSpeeds, ite_eq_left (by rw [Fin.val_zero]; omega)]
  simp

section
variable {z : ℚ} (hmk : m < k) (hB : (1 + 2 / (k : ℚ)) ^ m < k)
include hB

omit [NeZero k] in
private theorem one_lt_slow_ratio : 1 < k / (1 + 2 / (k : ℚ)) ^ m := by
  rwa [one_lt_div (by positivity)]

omit [NeZero k] in
private theorem slow_lt (i : Fin k) :
    1 + (k / (1 + 2 / (k : ℚ)) ^ m - 1) * (i / k) < k / (1 + 2 / (k : ℚ)) ^ m := by
  have hk0 : (0 : ℚ) < k := by exact_mod_cast i.pos
  have h1 : ((i : ℕ) : ℚ) / k < 1 := by
    rw [div_lt_one hk0]
    exact_mod_cast i.2
  nlinarith [one_lt_slow_ratio hB]

include hmk

omit [NeZero k] in
theorem strictMono_outlierSpeeds (hz : 1 < z) (hzR : z < 1 + 2 / k) :
    StrictMono (outlierSpeeds k m z) := by
  have hk0 : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hz0 : 0 < z := by linarith
  intro i j hij
  have hij' : (i : ℕ) < j := hij
  have hj := j.2
  unfold outlierSpeeds
  split_ifs with h1 h2 h2
  · have h3 : ((i : ℕ) : ℚ) / k < (j : ℕ) / k := by
      gcongr
    have := one_lt_slow_ratio hB
    have := mul_lt_mul_of_pos_left h3 (sub_pos.mpr this)
    linarith
  · refine (slow_lt hB i).trans ?_
    have h3 : z ^ (k - (j : ℕ)) ≤ (1 + 2 / (k : ℚ)) ^ m :=
      (pow_le_pow_right₀ hz.le (by omega)).trans (pow_le_pow_left₀ hz0.le hzR.le m)
    calc (k : ℚ) / (1 + 2 / (k : ℚ)) ^ m ≤ k / z ^ (k - (j : ℕ)) := by gcongr
      _ < _ := by gcongr; linarith
  · omega
  · have : z ^ (k - (j : ℕ)) < z ^ (k - (i : ℕ)) := pow_lt_pow_right₀ hz (by omega)
    gcongr

theorem isSpeeds_outlierSpeeds (hz : 1 < z) (hzR : z < 1 + 2 / k) :
    IsSpeeds fun i => (outlierSpeeds k m z i : ℝ) := by
  refine ⟨?_, fun i j h => Rat.cast_lt.mpr (strictMono_outlierSpeeds hmk hB hz hzR h)⟩
  beta_reduce
  rw [outlierSpeeds_zero hmk, Rat.cast_one]
  exact one_pos

theorem outlierSpeeds_slow :
    (outlierSpeeds k m z ⟨k - m - 1, by omega⟩ : ℝ) ≤
      k / (1 + 2 / (k : ℝ)) ^ m * outlierSpeeds k m z 0 := by
  have h := (slow_lt hB (⟨k - m - 1, by omega⟩ : Fin k)).le
  rw [outlierSpeeds_zero hmk, outlierSpeeds, ite_eq_left (by simp only; omega), Rat.cast_one,
    mul_one]
  have h := Rat.cast_le (K := ℝ) |>.mpr h
  push_cast at h ⊢
  exact h

end

/-- With these speeds there is no good time before `z ^ m / (k + 1)` laps. -/
theorem le_of_mem_arrivals_outlierSpeeds (hmk : m < k) {z : ℚ} (hz : 1 < z)
    (hzR : z < 1 + 2 / k) {x : ℝ} (hx : x ∈ arrivals fun i => (outlierSpeeds k m z i : ℝ)) :
    (z : ℝ) ^ m / (k + 1) ≤ x := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h0 : (outlierSpeeds k m z 0 : ℝ) = 1 := by rw [outlierSpeeds_zero hmk, Rat.cast_one]
  have hx1 := le_of_mem_arrivals (by rw [h0]; exact one_pos) hx
  obtain ⟨t, ⟨ht, hc⟩, hxt⟩ := hx
  beta_reduce at hxt
  rw [h0, one_mul] at hxt
  subst hxt
  by_contra! hlt
  have hD : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hD] at hx1
  rw [lt_div_iff₀ hD] at hlt
  have hz' : (1 : ℝ) < z := by exact_mod_cast hz
  have hzR' : (z : ℝ) < 1 + 2 / k := by
    have h := Rat.cast_lt (K := ℝ) |>.mpr hzR
    push_cast at h
    exact h
  have hz0 : (0 : ℝ) < z := by linarith
  -- the outlier that is near `1` at time `x`
  have hex : ∃ e : ℕ, x * (k + 1) < (z : ℝ) ^ e := ⟨m, hlt⟩
  have he := Nat.find_spec hex
  have hem : Nat.find hex ≤ m := Nat.find_min' hex hlt
  have he0 : Nat.find hex ≠ 0 := fun h => by
    rw [h, pow_zero] at he
    linarith
  have hemin := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
  generalize Nat.find hex = e at he hem he0 hemin
  rw [not_lt] at hemin
  have hzk : (z : ℝ) * k < k + 2 := by
    calc (z : ℝ) * k < (1 + 2 / k) * k := by gcongr
      _ = k + 2 := by field_simp
  have hpow : (z : ℝ) ^ e = z ^ (e - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hze : 0 < (z : ℝ) ^ e := by positivity
  have hv : (outlierSpeeds k m z ⟨k - e, by omega⟩ : ℝ) = (k + 2) / z ^ e := by
    rw [outlierSpeeds, ite_eq_right (by simp only; omega)]
    simp only [Nat.sub_sub_self (by omega : e ≤ k)]
    push_cast
    rfl
  refine absurd (hc ⟨k - e, by omega⟩) (not_le.mpr (norm_coe_lt 1 ?_ ?_))
  · beta_reduce
    rw [hv, Int.cast_one, div_mul_eq_mul_div, lt_div_iff₀ hze]
    have h1 : (1 : ℝ) - 1 / (k + 1) = k / (k + 1) := by field_simp; ring
    rw [h1, div_mul_eq_mul_div, div_lt_iff₀ hD, hpow]
    have h2 : 0 < (z : ℝ) ^ (e - 1) := by positivity
    calc (k : ℝ) * (z ^ (e - 1) * z) = z ^ (e - 1) * (z * k) := by ring
      _ < z ^ (e - 1) * (k + 2) := by gcongr
      _ ≤ x * (k + 1) * (k + 2) := by gcongr
      _ = _ := by ring
  · beta_reduce
    rw [hv, Int.cast_one, div_mul_eq_mul_div, div_lt_iff₀ hze]
    have h1 : (1 : ℝ) + 1 / (k + 1) = (k + 2) / (k + 1) := by field_simp; ring
    rw [h1, div_mul_eq_mul_div, lt_div_iff₀ hD]
    calc ((k : ℝ) + 2) * x * (k + 1) = (k + 2) * (x * (k + 1)) := by ring
      _ < _ := by gcongr

omit [NeZero k] in
/-- Positive rational speeds are proportional to integer speeds. -/
theorem exists_nat_speeds (v : Fin k → ℚ) (hv : ∀ i, 0 < v i) :
    ∃ (N : ℕ) (u : Fin k → ℕ), 0 < N ∧ ∀ i, (u i : ℝ) = N * (v i : ℝ) := by
  refine ⟨∏ i, (v i).den, fun i => (v i).num.toNat * ∏ j ∈ Finset.univ.erase i, (v j).den,
    Finset.prod_pos fun i _ => (v i).den_pos, fun i => ?_⟩
  have h1 : (((v i).num.toNat : ℕ) : ℝ) = ((v i).num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr (hv i)).le
  have h2 : ((v i).den : ℝ) ≠ 0 := by exact_mod_cast (v i).den_ne_zero
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  push_cast
  rw [h1, Rat.cast_def (v i)]
  field_simp

/-- Integer speeds proportional to `outlierSpeeds k m z`. -/
theorem exists_nat_outliers (hmk : m < k) (hB : (1 + 2 / (k : ℝ)) ^ m < k) {z : ℚ} (hz : 1 < z)
    (hzR : z < 1 + 2 / k) : ∃ v : Fin k → ℕ, IsSpeeds (fun i => (v i : ℝ)) ∧
      (v ⟨k - m - 1, by omega⟩ : ℝ) ≤ k / (1 + 2 / (k : ℝ)) ^ m * v 0 ∧
      arrivals (fun i => (v i : ℝ)) = arrivals fun i => (outlierSpeeds k m z i : ℝ) := by
  have hBq : (1 + 2 / (k : ℚ)) ^ m < k := by
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    exact hB
  have hmono := strictMono_outlierSpeeds hmk hBq hz hzR
  have hpos : ∀ i, 0 < outlierSpeeds k m z i := fun i =>
    (show 0 < outlierSpeeds k m z 0 by rw [outlierSpeeds_zero hmk]; exact one_pos).trans_le
      (hmono.monotone (Fin.zero_le i))
  obtain ⟨N, u, hN, hu⟩ := exists_nat_speeds _ hpos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsp := isSpeeds_outlierSpeeds hmk hBq hz hzR
  refine ⟨u, ⟨?_, fun i j hij => ?_⟩, ?_, ?_⟩
  · simp only [hu]
    exact mul_pos hN' hsp.1
  · simp only [hu]
    exact mul_lt_mul_of_pos_left (hsp.2 hij) hN'
  · rw [hu, hu, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (outlierSpeeds_slow hmk hBq) hN'.le
  · simp only [hu]
    exact arrivals_const_mul hN' _

/-- For every number below `B / (k + 1)` there are admissible integer speeds that arrive later. -/
theorem exists_outliers (hk : 3 ≤ k) (hmk : m < k) (hB : (1 + 2 / (k : ℝ)) ^ m ≤ 2 + 1 / k)
    {c : ℝ} (hc : c < (1 + 2 / (k : ℝ)) ^ m / (k + 1)) :
    ∃ v : Fin k → ℕ, IsSpeeds (fun i => (v i : ℝ)) ∧
      (v ⟨k - m - 1, by omega⟩ : ℝ) ≤ k / (1 + 2 / (k : ℝ)) ^ m * v 0 ∧
      (c : EReal) < tau fun i => (v i : ℝ) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hBk : (1 + 2 / (k : ℝ)) ^ m < k := by
    have : 1 / (k : ℝ) < 1 := by rw [div_lt_one hk0]; linarith
    linarith
  have hcont : Continuous fun z : ℝ => z ^ m / (k + 1) := by fun_prop
  obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds
    ((isOpen_Ioi.preimage hcont).mem_nhds hc) ⟨_, sub_one_lt (1 + 2 / (k : ℝ))⟩
  have h1 : max 1 l < 1 + 2 / (k : ℝ) := max_lt (lt_add_of_pos_right _ (by positivity)) hl
  obtain ⟨z, hz, hzR⟩ := exists_rat_btwn h1
  obtain ⟨hz1, hzl⟩ := max_lt_iff.mp hz
  have hz1 : 1 < z := by exact_mod_cast hz1
  have hcz : c < (z : ℝ) ^ m / (k + 1) := hl' ⟨hzl, hzR.le⟩
  have hzR : z < 1 + 2 / (k : ℚ) := by
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    exact hzR
  obtain ⟨v, hv, hs, ha⟩ := exists_nat_outliers hmk hBk hz1 hzR
  refine ⟨v, hv, hs, (EReal.coe_lt_coe_iff.mpr hcz).trans_le (le_tau fun x hx => ?_)⟩
  rw [ha] at hx
  exact le_of_mem_arrivals_outlierSpeeds hmk hz1 hzR hx

/-! ### Theorem 1.8 -/

/-- **Theorem 1.8 (outliers).** Let `B = (1 + 2 / k) ^ m ≤ 2 + 1 / k`. Over all speeds with
`v_{k-m} ≤ (k / B) v₁` the supremum of `τ` is `B / (k + 1)`. By `tau_lt_of_outliers` it is not
attained. -/
theorem iSup_tau_outliers (hk : 3 ≤ k) (hm : 1 ≤ m) (hmk : m < k)
    (hB : (1 + 2 / (k : ℝ)) ^ m ≤ 2 + 1 / k) :
    ⨆ (v : Fin k → ℝ) (_ : IsSpeeds v)
      (_ : v ⟨k - m - 1, by omega⟩ ≤ k / (1 + 2 / (k : ℝ)) ^ m * v 0), tau v =
      (((1 + 2 / (k : ℝ)) ^ m / (k + 1) : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun v => iSup₂_le fun hv hs =>
    (tau_lt_of_outliers hv hm hmk hB hs).le) (EReal.ge_of_forall_gt_iff_ge.mp fun c hc => ?_)
  obtain ⟨v, hv, hs, h⟩ := exists_outliers hk hmk hB (EReal.coe_lt_coe_iff.mp hc)
  exact h.le.trans (le_iSup_of_le (fun i => (v i : ℝ)) (le_iSup₂_of_le hv hs le_rfl))

/-- **Theorem 1.8 for integer speeds.** The supremum is the same. -/
theorem iSup_tau_outliers_nat (hk : 3 ≤ k) (hm : 1 ≤ m) (hmk : m < k)
    (hB : (1 + 2 / (k : ℝ)) ^ m ≤ 2 + 1 / k) :
    ⨆ (v : Fin k → ℕ) (_ : IsSpeeds fun i => (v i : ℝ))
      (_ : (v ⟨k - m - 1, by omega⟩ : ℝ) ≤ k / (1 + 2 / (k : ℝ)) ^ m * v 0),
        tau (fun i => (v i : ℝ)) =
      (((1 + 2 / (k : ℝ)) ^ m / (k + 1) : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun v => iSup₂_le fun hv hs =>
    (tau_lt_of_outliers hv hm hmk hB hs).le) (EReal.ge_of_forall_gt_iff_ge.mp fun c hc => ?_)
  obtain ⟨v, hv, hs, h⟩ := exists_outliers hk hmk hB (EReal.coe_lt_coe_iff.mp hc)
  exact h.le.trans (le_iSup_of_le v (le_iSup₂_of_le hv hs le_rfl))

end Paper3
