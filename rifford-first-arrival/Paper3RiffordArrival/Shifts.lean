module

public import Paper3RiffordArrival.Arrival
import Paper3RiffordArrival.Refinement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Theorem 4.8 and Proposition 4.9: runners with arbitrary starting positions

Runner `i` is at `v i * t + β i` at time `t`. Theorem 4.8 (`shifted_dispersion`) finds an early good
time if no window of ratio `Q ^ 4` contains more than `M ≤ k / 2` of the speeds and the slow runners
start at the origin. The proof applies the successive refinement of `Refinement.lean` to the bands
`[Q ^ j, Q ^ (j + 1))` of speeds. Proposition 4.9 (`half_sharp`) shows that the fraction one half
cannot be improved: there are examples without a good time in which every window contains at most
`⌊(k + 1) / 2⌋ + 1` speeds.
-/

public section
noncomputable section

namespace Paper3

open MeasureTheory Set Filter Topology

variable {k : ℕ} [NeZero k]

/-! ### Theorem 4.8 -/

section

variable {v β : Fin k → ℝ} {Q : ℕ}

/-- The runners other than the slowest with speed in `[Q ^ j, Q ^ (j + 1))`. -/
private def band (v : Fin k → ℝ) (Q j : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i => i ≠ 0 ∧ (Q : ℝ) ^ j ≤ v i ∧ v i < (Q : ℝ) ^ (j + 1)

private theorem mem_band {j : ℕ} {i : Fin k} :
    i ∈ band v Q j ↔ i ≠ 0 ∧ (Q : ℝ) ^ j ≤ v i ∧ v i < (Q : ℝ) ^ (j + 1) := by
  simp [band]

/-- Consecutive bands are disjoint and fill an interval. -/
private theorem sum_card_band (hQ : 1 ≤ Q) (a n : ℕ) :
    ∑ j ∈ Finset.range n, (band v Q (a + j)).card ≤
      (Finset.univ.filter fun i => i ≠ 0 ∧ (Q : ℝ) ^ a ≤ v i ∧ v i < (Q : ℝ) ^ (a + n)).card := by
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (Nat.add_le_add_right ih _).trans ?_
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun i hi => ?_
      rw [Finset.mem_union, mem_band, Finset.mem_filter] at hi
      rw [Finset.mem_filter]
      rcases hi with ⟨-, h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨Finset.mem_univ _, h0, h1, h2.trans_le (pow_le_pow_right₀ hQ1 (by omega))⟩
      · exact ⟨Finset.mem_univ _, h0, (pow_le_pow_right₀ hQ1 (by omega)).trans h1, h2⟩
    · refine Finset.disjoint_left.mpr fun i hi hi' => ?_
      rw [Finset.mem_filter] at hi
      exact absurd (mem_band.mp hi').2.1 (not_le.mpr hi.2.2.2)

omit [NeZero k] in
/-- The union bound over one band. -/
private theorem volume_band_le {A : Set ℝ} {E : Fin k → Set ℝ} {x : ℝ}
    (s : Finset (Fin k)) (h : ∀ i ∈ s, volume (A ∩ E i) ≤ ENNReal.ofReal x) :
    volume (A ∩ ⋃ i ∈ s, E i) ≤ ENNReal.ofReal (s.card * x) := by
  rw [inter_iUnion₂]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Any four consecutive budgets have sum less than `1`. -/
private theorem budget_sum {M : ℕ} {h Θ δ D ρ : ℝ} {p : ℕ → ℝ} (hQ1 : 1 < Q) (hv0 : v 0 = 1)
    (hvpos : ∀ i, 1 ≤ v i)
    (hwin : ∀ b : ℝ, 1 ≤ b →
      (Finset.univ.filter fun i => b ≤ v i ∧ v i ≤ (Q : ℝ) ^ 4 * b).card ≤ M)
    (hδ0 : 0 < δ) (hδD : δ * D = 1) (hΘ0 : 0 < Θ) (hΘh : Θ * (h + 3) = 2) (hhD : h = D - 2 * M)
    (hh1 : 1 ≤ h) (hρ1 : 1 ≤ ρ) (hρM : 2 * M * (ρ ^ 2 - 1) < h / 2)
    (hp0 : p 0 = δ / Θ) (hps : ∀ j, p (j + 1) = 2 * δ * (band v Q j).card * ρ ^ 2) (j : ℕ) :
    p j + p (j + 1) + p (j + 2) + p (j + 3) < 1 := by
  have hQr : (1 : ℝ) < Q := by exact_mod_cast hQ1
  have hQ4 : (1 : ℝ) ≤ (Q : ℝ) ^ 4 := one_le_pow₀ hQr.le
  cases j with
  | zero =>
    have h1 : (∑ j ∈ Finset.range 3, (band v Q (0 + j)).card) + 1 ≤ M := by
      refine (Nat.add_le_add_right (sum_card_band hQ1.le 0 3) 1).trans ?_
      rw [← Finset.card_insert_of_notMem (a := (0 : Fin k)) (by simp)]
      refine (Finset.card_le_card fun i hi => ?_).trans (hwin 1 le_rfl)
      rw [Finset.mem_filter, mul_one]
      rw [Finset.mem_insert, Finset.mem_filter] at hi
      refine ⟨Finset.mem_univ _, hvpos i, ?_⟩
      rcases hi with rfl | ⟨-, -, -, h2⟩
      · rwa [hv0]
      · exact h2.le.trans (pow_le_pow_right₀ hQr.le (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
    have h2 : ((band v Q 0).card : ℝ) + (band v Q 1).card + (band v Q 2).card + 1 ≤ M := by
      exact_mod_cast h1
    have h3 : δ / Θ = δ * ((h + 3) / 2) := by
      rw [div_eq_iff hΘ0.ne']
      linear_combination -(δ / 2) * hΘh
    have h4 : 0 ≤ ρ ^ 2 - 1 := by nlinarith
    have h5 : (((band v Q 0).card : ℝ) + (band v Q 1).card + (band v Q 2).card) * ρ ^ 2 ≤
        (M - 1) * ρ ^ 2 := by gcongr; linarith
    have h6 : (h + 3) / 2 + 2 * (((band v Q 0).card : ℝ) + (band v Q 1).card +
        (band v Q 2).card) * ρ ^ 2 < D := by nlinarith
    have h7 := mul_lt_mul_of_pos_left h6 hδ0
    rw [hδD] at h7
    rw [hp0, h3, hps 0, hps 1, hps 2]
    linarith
  | succ j =>
    have h1 : ∑ i ∈ Finset.range 4, (band v Q (j + i)).card ≤ M := by
      refine (sum_card_band hQ1.le j 4).trans
        ((Finset.card_le_card fun i hi => ?_).trans (hwin ((Q : ℝ) ^ j) (one_le_pow₀ hQr.le)))
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.2.1, by rw [← pow_add, add_comm 4 j]; exact hi.2.2.2.le⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at h1
    have h2 : ((band v Q j).card : ℝ) + (band v Q (j + 1)).card + (band v Q (j + 2)).card +
        (band v Q (j + 3)).card ≤ M := by exact_mod_cast h1
    have h5 : (((band v Q j).card : ℝ) + (band v Q (j + 1)).card + (band v Q (j + 2)).card +
        (band v Q (j + 3)).card) * ρ ^ 2 ≤ M * ρ ^ 2 := by gcongr
    have h6 : 2 * (((band v Q j).card : ℝ) + (band v Q (j + 1)).card + (band v Q (j + 2)).card +
        (band v Q (j + 3)).card) * ρ ^ 2 < D := by linarith
    have h7 := mul_lt_mul_of_pos_left h6 hδ0
    rw [hδD] at h7
    rw [hps j, show j + 1 + 1 = (j + 1) + 1 by ring, hps (j + 1),
      show j + 1 + 2 = (j + 2) + 1 by ring, hps (j + 2),
      show j + 1 + 3 = (j + 3) + 1 by ring, hps (j + 3)]
    linarith

private theorem phase_near {x b s t δ w : ℝ} {q : ℤ} (hx : 0 ≤ x) (h : |x * s + b - q| < δ)
    (h' : x * |s - t| ≤ w) : |x * t + b - q| < δ + w := by
  calc |x * t + b - q| = |(x * s + b - q) - x * (s - t)| := by congr 1; ring
    _ ≤ |x * s + b - q| + |x * (s - t)| := abs_sub _ _
    _ = |x * s + b - q| + x * |s - t| := by rw [abs_mul, abs_of_nonneg hx]
    _ < δ + w := add_lt_add_of_lt_of_le h h'

/-- The refinement argument: the budgets `p` bound the mass removed in the stages. Here `r ≥ 6` is a
lower bound for the number of laps of a runner in band `j + 1` during a cell of level `j`, and a runner
in band `j` moves by at most `δ / r` during a cell of level `j + 1`. -/
private theorem early_good {N : ℕ} {δ Θ r ρ : ℝ} {p : ℕ → ℝ} (hQ1 : 1 < Q) (hv0 : v 0 = 1)
    (hvpos : ∀ i, 1 ≤ v i) (hβ : ∀ i, v i < Q → β i = 0) (hδ0 : 0 < δ) (hδΘ : δ < Θ)
    (hΘ2 : Θ ≤ 1 / 2) (hδ4 : δ ≤ 1 / 4) (hN : 0 < N) (hr : 6 ≤ r) (hρ : ρ = 1 + 1 / r)
    (hN1 : (Θ - δ) / N ≤ δ * (1 / r)) (hN2 : r ≤ Q * (Θ - δ) / N)
    (hp0 : p 0 = δ / Θ) (hps : ∀ j, p (j + 1) = 2 * δ * (band v Q j).card * ρ ^ 2)
    (hsum : ∀ j, p j + p (j + 1) + p (j + 2) + p (j + 3) < 1) :
    ∃ t, 0 < t ∧ t < Θ ∧ ∀ i, δ ≤ ‖((v i * t + β i : ℝ) : UnitAddCircle)‖ := by
  have hQr : (1 : ℝ) < Q := by exact_mod_cast hQ1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr0 : 0 < r := by linarith
  have hΘ0 : 0 < Θ := by linarith
  have hL0 : 0 < Θ - δ := by linarith
  have hr6' : 1 / r ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hr
  have hρ1 : 1 ≤ ρ := by rw [hρ]; linarith [one_div_pos.mpr hr0]
  have hδρ : δ + δ * (1 / r) = δ * ρ := by rw [hρ]; ring
  have he2 : δ * ρ ≤ 1 / 2 := by nlinarith
  have he0 : 0 ≤ δ * ρ := by positivity
  have hpnn : ∀ j, 0 ≤ p j := by
    intro j
    cases j with
    | zero => rw [hp0]; positivity
    | succ j => rw [hps]; positivity
  -- the change of phase in one cell
  have hcell : ∀ (j : ℕ) (x s t : ℝ), 0 ≤ x → x < (Q : ℝ) ^ j →
      |s - t| ≤ (Θ - δ) / (N * (Q : ℝ) ^ j) → x * |s - t| ≤ δ * (1 / r) := by
    intro j x s t hx hxQ hst
    have hQj : (0 : ℝ) < (Q : ℝ) ^ j := by positivity
    calc x * |s - t| ≤ (Q : ℝ) ^ j * ((Θ - δ) / (N * (Q : ℝ) ^ j)) := by gcongr
      _ = (Θ - δ) / N := by field_simp
      _ ≤ _ := hN1
  -- stage 1: runners that start at the origin
  have hbad1 : ∀ s ∈ Ico δ Θ, ∀ t ∈ Ico δ Θ, |s - t| ≤ (Θ - δ) / (N * (Q : ℝ) ^ 1) →
      s ∈ {s | ∃ i ∈ band v Q 0, ‖((v i * s + β i : ℝ) : UnitAddCircle)‖ < δ} →
      t ∈ ⋃ i ∈ band v Q 0, hits (δ * ρ) (v i) := by
    rintro s ⟨hs, -⟩ t - hst ⟨i, hi, hsi⟩
    obtain ⟨-, -, hiQ⟩ := mem_band.mp hi
    rw [zero_add] at hiQ
    have hvi := hvpos i
    have hb := hβ i (by rwa [pow_one] at hiQ)
    rw [UnitAddCircle.norm_eq] at hsi
    refine mem_iUnion₂.mpr ⟨i, hi, round (v i * s + β i), ?_, ?_⟩
    · by_contra! h1
      have h2 : (round (v i * s + β i) : ℝ) ≤ 0 := by
        exact_mod_cast (by omega : round (v i * s + β i) ≤ 0)
      have h3 := (abs_lt.mp hsi).2
      have h4 : s ≤ v i * s := le_mul_of_one_le_left (by linarith) hvi
      linarith
    · have h1 := phase_near (by linarith) hsi (hcell 1 (v i) s t (by linarith) hiQ hst)
      rw [hδρ, hb, add_zero] at h1
      rwa [hb]
  have hE₁ : volume (Ico 0 Θ ∩ ⋃ i ∈ band v Q 0, hits (δ * ρ) (v i)) ≤
      ENNReal.ofReal (p 1 * Θ) := by
    refine (volume_band_le (x := 2 * (δ * ρ) * Θ) _ fun i _ =>
      volume_hits_le he0 he2 (by linarith [hvpos i]) hΘ0.le).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show p 1 = _ from hps 0]
    have h1 : ρ ≤ ρ ^ 2 := by nlinarith
    calc ((band v Q 0).card : ℝ) * (2 * (δ * ρ) * Θ) = 2 * δ * (band v Q 0).card * ρ * Θ := by ring
      _ ≤ _ := by gcongr
  -- the later stages
  have hbad2 : ∀ j, ∀ s ∈ Ico δ Θ, ∀ t ∈ Ico δ Θ, |s - t| ≤ (Θ - δ) / (N * (Q : ℝ) ^ (j + 2)) →
      s ∈ {s | ∃ i ∈ band v Q (j + 1), ‖((v i * s + β i : ℝ) : UnitAddCircle)‖ < δ} →
      t ∈ ⋃ i ∈ band v Q (j + 1), near (δ * ρ) (v i) (β i) := by
    rintro j s - t - hst ⟨i, hi, hsi⟩
    obtain ⟨-, -, hiQ⟩ := mem_band.mp hi
    have hvi := hvpos i
    refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
    rw [UnitAddCircle.norm_eq] at hsi
    have h1 := phase_near (by linarith) hsi (hcell (j + 2) (v i) s t (by linarith) hiQ hst)
    rw [hδρ] at h1
    exact (norm_le_abs_sub _ _).trans_lt h1
  have hE : ∀ j c, volume (Ico c (c + (Θ - δ) / (N * (Q : ℝ) ^ j)) ∩
      ⋃ i ∈ band v Q (j + 1), near (δ * ρ) (v i) (β i)) ≤
      ENNReal.ofReal (p (j + 2) * ((Θ - δ) / (N * (Q : ℝ) ^ j))) := by
    intro j c
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (Θ - δ) / (N * (Q : ℝ) ^ j) := ⟨_, rfl⟩
    have hQj : (0 : ℝ) < (Q : ℝ) ^ j := by positivity
    have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
    rw [← hℓ]
    have h1 : r ≤ (Q : ℝ) ^ (j + 1) * ℓ := by
      have : (Q : ℝ) ^ (j + 1) * ℓ = Q * (Θ - δ) / N := by rw [hℓ, pow_succ]; field_simp
      rwa [this]
    refine (volume_band_le (x := 2 * (δ * ρ) * (ℓ * ρ)) _ fun i hi => ?_).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    · have hvi : 0 < v i := by linarith [hvpos i]
      refine (volume_near_le he0 hvi hℓ0.le (β i) c).trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : r ≤ v i * ℓ := h1.trans (by gcongr; exact (mem_band.mp hi).2.1)
      have h3 : 1 / v i ≤ ℓ * (1 / r) := by
        rw [mul_one_div, div_le_div_iff₀ hvi hr0]
        linarith
      have h4 : ℓ + 1 / v i ≤ ℓ * ρ := by rw [hρ]; linarith
      gcongr
    · rw [show j + 2 = (j + 1) + 1 from rfl, hps (j + 1)]
      ring
  -- all speeds are smaller than `Q ^ J`
  obtain ⟨B, hB⟩ := (Set.finite_range v).bddAbove
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt B hQr
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := exists_survivor
    (bad := fun j => {s | ∃ i ∈ band v Q j, ‖((v i * s + β i : ℝ) : UnitAddCircle)‖ < δ})
    hδ0.le hδΘ hN (by omega) hpnn
    (by rw [hp0, div_mul_cancel₀ _ hΘ0.ne']) hbad1 hbad2 hE₁ hE hsum J
  refine ⟨t, by linarith, ht2, fun i => ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  · rw [hv0, one_mul, hβ 0 (by rwa [hv0]), add_zero]
    exact le_norm_coe 0 (by push_cast; linarith) (by push_cast; linarith)
  · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (hvpos i) hQr
    have hjJ : j < J := (pow_lt_pow_iff_right₀ hQr).mp
      ((hj1.trans (hB (mem_range_self i))).trans_lt hJ)
    by_contra! hlt
    exact ht j hjJ ⟨i, mem_band.mpr ⟨hi, hj1, hj2⟩, hlt⟩

/-- **Theorem 4.8 (concentration with shifts).** The slowest speed is `1`, and runners slower than `Q`
start at the origin. If every window `[b, Q⁴ b]` with `b ≥ 1` contains at most `M ≤ k / 2` of the
speeds, then there is a time `0 < t < Θ` at which every runner is at distance at least `1 / (k + 1)`
from the origin. The manuscript assumes `β i = 0` for all `v i < Q²`. -/
theorem shifted_dispersion {v β : Fin k → ℝ} {M r Q : ℕ} {h Θ : ℝ} (hk : 3 ≤ k) (hM : M ≤ k / 2)
    (hh : h = (k : ℝ) + 1 - 2 * M) (hr : r = ⌈6 * k / h⌉₊) (hQ : Q = 2 * (k + 1) * r ^ 2)
    (hΘ : Θ = 2 / (h + 3)) (hv : StrictMono v) (hv0 : v 0 = 1) (hβ : ∀ i, v i < Q → β i = 0)
    (hwin : ∀ b : ℝ, 1 ≤ b →
      (Finset.univ.filter fun i => b ≤ v i ∧ v i ≤ (Q : ℝ) ^ 4 * b).card ≤ M) :
    ∃ t, 0 < t ∧ t < Θ ∧ ∀ i, 1 / ((k : ℝ) + 1) ≤ ‖((v i * t + β i : ℝ) : UnitAddCircle)‖ := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hMk : 2 * (M : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * M ≤ k)
  -- `r > 6` and `Q > 1`
  have hrpos : 0 < r := by
    rw [hr, Nat.ceil_pos]
    exact div_pos (by linarith) (by linarith)
  have hQ1 : 1 < Q := by
    have : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hrpos
    rw [hQ]
    nlinarith
  have hQr : (1 : ℝ) < Q := by exact_mod_cast hQ1
  have hQ4 : (1 : ℝ) ≤ (Q : ℝ) ^ 4 := one_le_pow₀ hQr.le
  have hM1 : 1 ≤ M := by
    refine le_trans (Finset.card_pos.mpr ⟨0, ?_⟩) (hwin 1 le_rfl)
    rw [Finset.mem_filter, hv0]
    exact ⟨Finset.mem_univ _, le_rfl, by linarith⟩
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hh1 : 1 ≤ h := by linarith
  have hh2 : h ≤ k - 1 := by linarith
  have hrh : 6 * (k : ℝ) / h ≤ r := hr ▸ Nat.le_ceil _
  have hr6 : (6 : ℝ) < r := by
    refine lt_of_lt_of_le ?_ hrh
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = k + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by linarith
  have hhD : h = D - 2 * M := by rw [hD, hh]
  have hQD : (Q : ℝ) = 2 * D * r ^ 2 := by rw [hQ, hD]; push_cast; ring
  rw [← hD]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / D := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδD : δ * D = 1 := by rw [hδ]; field_simp
  rw [← hδ]
  have hΘ0 : 0 < Θ := by rw [hΘ]; exact div_pos two_pos (by linarith)
  have hΘh : Θ * (h + 3) = 2 := by rw [hΘ]; exact div_mul_cancel₀ _ (by linarith)
  have hΘ2 : Θ ≤ 1 / 2 := by nlinarith
  -- the length of `[δ, Θ)`
  have hLD : 3 / 5 ≤ (Θ - δ) * D := by
    have h1 : Θ * D * (h + 3) = 2 * D := by linear_combination D * hΘh
    have h2 : 8 / 5 ≤ Θ * D := by
      refine le_of_mul_le_mul_right ?_ (show 0 < h + 3 by linarith)
      rw [h1]
      linarith
    linarith
  have hL0 : 0 < Θ - δ := pos_of_mul_pos_left (by linarith) hD0.le
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈(Θ - δ) * D * r⌉₊ := ⟨_, rfl⟩
  have hLDr : 1 ≤ (Θ - δ) * D * r := by nlinarith
  have hN1 : (Θ - δ) * D * r ≤ N := hN ▸ Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * ((Θ - δ) * D * r) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ (Θ - δ) * D * r by linarith)).le
    rw [← hN] at this
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hN3 : (Θ - δ) / N ≤ δ * (1 / r) := by
    rw [div_le_iff₀ hN0]
    calc Θ - δ = δ * (1 / r) * ((Θ - δ) * D * r) := by
          field_simp
          linear_combination -hδD
      _ ≤ _ := by gcongr
  have hN4 : (r : ℝ) ≤ Q * (Θ - δ) / N := by
    rw [le_div_iff₀ hN0, hQD]
    calc (r : ℝ) * N ≤ r * (2 * ((Θ - δ) * D * r)) := by gcongr
      _ = _ := by ring
  -- the enlarged radius
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 + 1 / r := ⟨_, rfl⟩
  have hρ1 : 1 ≤ ρ := by rw [hρ]; linarith [one_div_pos.mpr hr0]
  have hδ4 : δ ≤ 1 / 4 := by
    rw [hδ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hvpos : ∀ i, 1 ≤ v i := fun i => hv0 ▸ hv.monotone (Fin.zero_le i)
  -- the budgets
  have hρM : 2 * M * (ρ ^ 2 - 1) < h / 2 := by
    have h1 : 6 * (k : ℝ) * (1 / r) ≤ h := by
      rw [div_le_iff₀ (by linarith)] at hrh
      rw [mul_one_div, div_le_iff₀ hr0]
      linarith
    have h2 : 0 < 1 / (r : ℝ) := one_div_pos.mpr hr0
    have h3 : ρ ^ 2 - 1 < 3 * (1 / r) := by rw [hρ]; nlinarith
    have h4 : 0 ≤ ρ ^ 2 - 1 := by nlinarith
    nlinarith
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, p = fun j =>
      Nat.casesOn j (δ / Θ) fun j => 2 * δ * (band v Q j).card * ρ ^ 2 := ⟨_, rfl⟩
  have hp0 : p 0 = δ / Θ := congrFun hp 0
  have hps : ∀ j, p (j + 1) = 2 * δ * (band v Q j).card * ρ ^ 2 := fun j => congrFun hp (j + 1)
  have hsum := budget_sum hQ1 hv0 hvpos hwin hδ0 hδD hΘ0 hΘh hhD hh1 hρ1 hρM hp0 hps
  exact early_good hQ1 hv0 hvpos hβ hδ0 (by linarith) hΘ2 hδ4 hNpos hr6.le hρ hN3 hN4 hp0 hps hsum

end

/-- The consequence of Theorem 4.8 for a common start, for every `k ≥ 3`: delay to half a lap forces more
than half of the speeds into a window of ratio `(72 (k + 1) k²)⁴`. -/
theorem half_lap_majority {v : Fin k → ℝ} (hk : 3 ≤ k) (hv : IsSpeeds v)
    (h : ((1 / 2 : ℝ) : EReal) ≤ tau v) :
    ∃ b : ℝ, 0 < b ∧ k < 2 * (Finset.univ.filter fun i =>
      b ≤ v i ∧ v i ≤ (72 * ((k : ℝ) + 1) * k ^ 2) ^ 4 * b).card := by
  by_contra! hne
  obtain ⟨hv0, hvm⟩ := hv
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hM1 : 2 * ((k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = k + 1 - 2 * ((k / 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = ⌈6 * k / x⌉₊ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * (k + 1) * r ^ 2 := ⟨_, rfl⟩
  have hr6 : (r : ℝ) ≤ 6 * k := by
    have : r ≤ 6 * k := by
      rw [hr, Nat.ceil_le]
      push_cast
      exact div_le_self (by positivity) hx1
    exact_mod_cast this
  have hQ72 : (Q : ℝ) ≤ 72 * ((k : ℝ) + 1) * k ^ 2 := by
    rw [hQ]
    push_cast
    calc 2 * ((k : ℝ) + 1) * r ^ 2 ≤ 2 * ((k : ℝ) + 1) * (6 * k) ^ 2 := by gcongr
      _ = _ := by ring
  obtain ⟨t, ht0, ht1, ht⟩ := shifted_dispersion (v := fun i => v i / v 0) (β := fun _ => 0) hk le_rfl
    hx hr hQ rfl (fun i j hij => div_lt_div_of_pos_right (hvm hij) hv0) (div_self hv0.ne')
    (fun _ _ => rfl) (fun b hb => by
      have h1 := hne (b * v 0) (by positivity)
      rw [Nat.le_div_iff_mul_le two_pos, mul_comm]
      refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun i hi => ?_)) h1
      rw [Finset.mem_filter] at hi ⊢
      obtain ⟨h2, h3, h4⟩ := hi
      rw [le_div_iff₀ hv0] at h3
      rw [div_le_iff₀ hv0] at h4
      refine ⟨h2, h3, h4.trans ?_⟩
      rw [mul_assoc]
      gcongr)
  refine absurd h (not_le.mpr (lt_of_le_of_lt (iInf₂_le t ⟨t / v 0, ⟨by positivity, fun i => ?_⟩, ?_⟩)
    (EReal.coe_lt_coe_iff.mpr (ht1.trans_le ?_))))
  · rw [div_le_div_iff₀ (by linarith) two_pos]
    linarith
  · have := ht i
    rwa [add_zero, div_mul_eq_mul_div, mul_div_assoc] at this
  · rw [mul_div_cancel₀ _ hv0.ne']

/-! ### Proposition 4.9 -/

/-- **Proposition 4.9 (one half is the correct fraction).** With `m = ⌊(k + 1) / 2⌋ + 1`, for all `B`, `H`
and `V` there are rational speeds `1 = v₁ < … < v_k` and rational starts, equal to `0` for the speeds
less than `V`, such that every window `[b, B b]` contains at most `m` speeds and there is no good time
in `[0, H]`. -/
theorem half_sharp (hk : 5 ≤ k) (B H V : ℝ) :
    ∃ v β : Fin k → ℚ, v 0 = 1 ∧ StrictMono v ∧ (∀ i, (v i : ℝ) < V → β i = 0) ∧
      (∀ b : ℝ, 0 < b → (Finset.univ.filter fun i => b ≤ (v i : ℝ) ∧ (v i : ℝ) ≤ B * b).card ≤
        (k + 1) / 2 + 1) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ H →
        ∃ i, ‖(((v i : ℝ) * t + (β i : ℝ) : ℝ) : UnitAddCircle)‖ < 1 / ((k : ℝ) + 1) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (k + 1) / 2 + 1 := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨s, hs⟩ : ∃ s, s = k - m := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by omega
  have hsk : s + m = k := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmk : (k : ℝ) + 1 < 2 * m := by exact_mod_cast (by omega : k + 1 < 2 * m)
  obtain ⟨C, hC⟩ : ∃ C, C = ⌈B⌉₊ + 2 := ⟨_, rfl⟩
  have hCB : B < C := by
    rw [hC]
    push_cast
    linarith [Nat.le_ceil B]
  have hC1 : 1 < C := by omega
  have hC1' : (1 : ℝ) < C := by exact_mod_cast hC1
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 / ((k : ℝ) + 1) - 1 / (2 * m) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by
    rw [hγ, sub_pos]
    exact one_div_lt_one_div_of_lt (by positivity) hmk
  obtain ⟨N, hN⟩ := exists_nat_gt (|V| + (C : ℝ) ^ k + m * |H| / γ)
  have hCk : (0 : ℝ) < (C : ℝ) ^ k := by positivity
  have hq : 0 ≤ m * |H| / γ := by positivity
  have hNV : V < N := by linarith [le_abs_self V, abs_nonneg V]
  have hNC : (C : ℝ) ^ k < N := by linarith [abs_nonneg V]
  have hNH : m * |H| / γ < N := by linarith [abs_nonneg V]
  have hN0 : (0 : ℝ) < N := hCk.trans hNC
  have hN0' : (0 : ℚ) < N := by exact_mod_cast hN0
  have hNC' : (C : ℚ) ^ k < N := by exact_mod_cast hNC
  obtain ⟨v, hv⟩ : ∃ v : Fin k → ℚ, v = fun i : Fin k =>
      if (i : ℕ) < s then (C : ℚ) ^ (i : ℕ) else N + ((i - s : ℕ) : ℚ) / N := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin k → ℚ, β = fun i : Fin k =>
      if (i : ℕ) < s then 0 else ((i - s : ℕ) : ℚ) / m := ⟨_, rfl⟩
  have hv1 : ∀ i : Fin k, (i : ℕ) < s → v i = (C : ℚ) ^ (i : ℕ) := fun i hi => by simp [hv, hi]
  have hv2 : ∀ i : Fin k, ¬ (i : ℕ) < s → v i = N + ((i - s : ℕ) : ℚ) / N := fun i hi => by
    simp [hv, hi]
  have hvN : ∀ i : Fin k, ¬ (i : ℕ) < s → (N : ℝ) ≤ v i := fun i hi => by
    rw [hv2 i hi]
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨v, β, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv1 0 (by rw [Fin.val_zero]; omega)]
    simp
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    by_cases hj : (j : ℕ) < s
    · rw [hv1 i (by omega), hv1 j hj]
      exact pow_lt_pow_right₀ (by exact_mod_cast hC1) hij'
    · by_cases hi : (i : ℕ) < s
      · rw [hv1 i hi, hv2 j hj]
        have h1 : (C : ℚ) ^ (i : ℕ) ≤ (C : ℚ) ^ k :=
          pow_le_pow_right₀ (by exact_mod_cast hC1.le) i.2.le
        have h2 : (0 : ℚ) ≤ ((j - s : ℕ) : ℚ) / N := by positivity
        linarith
      · rw [hv2 i hi, hv2 j hj]
        have h1 : ((i - s : ℕ) : ℚ) < ((j - s : ℕ) : ℚ) := by exact_mod_cast (by omega)
        gcongr
  · intro i hi
    have : (i : ℕ) < s := by
      by_contra h1
      exact absurd (hvN i h1) (not_le.mpr (hi.trans hNV))
    simp [hβ, this]
  · intro b hb
    by_cases hex : ∃ i : Fin k, (i : ℕ) < s ∧ b ≤ v i ∧ (v i : ℝ) ≤ B * b
    · -- a slow speed is alone in its window
      obtain ⟨i, his, hib, -⟩ := hex
      have hup : ∀ i : Fin k, (i : ℕ) < s → b ≤ v i → ∀ j : Fin k, (v j : ℝ) ≤ B * b →
          (j : ℕ) < s ∧ (j : ℕ) ≤ i := by
        intro i his hib j hj
        have h1 : (v j : ℝ) < (C : ℝ) ^ ((i : ℕ) + 1) := by
          calc (v j : ℝ) ≤ B * b := hj
            _ < C * b := by gcongr
            _ ≤ C * v i := by gcongr
            _ = _ := by rw [hv1 i his, pow_succ']; push_cast; ring
        have h2 : (j : ℕ) < s := by
          by_contra h3
          have h4 : (C : ℝ) ^ ((i : ℕ) + 1) ≤ (C : ℝ) ^ k := pow_le_pow_right₀ hC1'.le i.2
          linarith [hvN j h3]
        refine ⟨h2, ?_⟩
        rw [hv1 j h2] at h1
        push_cast at h1
        have := (pow_lt_pow_iff_right₀ hC1').mp h1
        omega
      refine le_trans (Finset.card_le_one.mpr fun a ha c hc => ?_) (by omega : 1 ≤ m)
      rw [Finset.mem_filter] at ha hc
      have ha' := hup i his hib a ha.2.2
      have hc' := hup i his hib c hc.2.2
      exact Fin.ext (le_antisymm (hup c hc'.1 hc.2.1 a ha.2.2).2 (hup a ha'.1 ha.2.1 c hc.2.2).2)
    · -- otherwise the window contains only fast speeds
      push Not at hex
      refine le_of_le_of_eq (Finset.card_le_card_of_injOn (t := Finset.range m)
        (fun i : Fin k => (i : ℕ) - s) (fun i hi => ?_) fun i hi j hj hij => ?_)
        (Finset.card_range m)
      · have := i.2
        simp only [Finset.coe_range, Set.mem_Iio]
        omega
      · have hslow : ∀ i ∈ (Finset.univ.filter fun i => b ≤ (v i : ℝ) ∧ (v i : ℝ) ≤ B * b),
            ¬ (i : ℕ) < s := by
          intro i hi h1
          rw [Finset.mem_filter] at hi
          exact absurd hi.2.2 (not_le.mpr (hex i h1 hi.2.1))
        have h1 := hslow i hi
        have h2 := hslow j hj
        refine Fin.ext ?_
        simp only at hij
        omega
  · intro t ht0 htH
    -- the runner `s + j` with `j ≡ - round (m N t)` modulo `m`
    obtain ⟨R, hR⟩ : ∃ R : ℤ, R = round (m * (N * t)) := ⟨_, rfl⟩
    have hR' : |m * (N * t) - R| ≤ 1 / 2 := hR ▸ abs_sub_round _
    have hmz : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (-R) hmz.ne')
    have hjm : j < m := by
      have := Int.emod_lt_of_pos (-R) hmz
      omega
    obtain ⟨q, hq'⟩ : ∃ q : ℤ, R + j = m * q := by
      refine ⟨-((-R) / m), ?_⟩
      have := Int.mul_ediv_add_emod (-R) m
      rw [hj] at this
      linear_combination this
    have hq'' : (R : ℝ) + j = m * q := by exact_mod_cast hq'
    refine ⟨⟨s + j, by omega⟩, ?_⟩
    have hns : ¬ s + j < s := by omega
    have e1 : ((v ⟨s + j, by omega⟩ : ℚ) : ℝ) = N + j / N := by
      rw [hv2 _ hns]
      simp
    have e2 : ((β ⟨s + j, by omega⟩ : ℚ) : ℝ) = j / m := by
      simp [hβ]
    rw [e1, e2]
    refine (norm_le_abs_sub _ q).trans_lt ?_
    have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm.le
    have e3 : ((N : ℝ) + j / N) * t + j / m - q = (m * (N * t) - R) / m + j * t / N := by
      field_simp
      linear_combination N * hq''
    have h1 : |(m * (N * t) - R) / m| ≤ 1 / (2 * m) := by
      rw [abs_div, abs_of_pos hm0, div_le_div_iff₀ hm0 (by positivity)]
      nlinarith
    have h2 : |(j : ℝ) * t / N| < γ := by
      rw [abs_of_nonneg (by positivity), div_lt_iff₀ hN0]
      rw [div_lt_iff₀ hγ0] at hNH
      calc (j : ℝ) * t ≤ m * |H| := by
            gcongr
            exact htH.trans (le_abs_self H)
        _ < _ := by linarith
    rw [e3]
    refine (abs_add_le _ _).trans_lt ?_
    rw [hγ] at h2
    linarith

/-- In Proposition 4.9 the windows contain at most the fraction `m / k` of the speeds, and `m / k` tends
to `1 / 2`. -/
theorem tendsto_half_sharp :
    Tendsto (fun k : ℕ => (((k + 1) / 2 + 1 : ℕ) : ℝ) / k) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) + 3 / 2 / k) atTop (𝓝 (1 / 2)) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (3 / 2 : ℝ)).const_add (1 / 2)
    rwa [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h2 : (k : ℝ) ≤ 2 * (((k + 1) / 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k ≤ 2 * ((k + 1) / 2 + 1))
    rw [div_le_div_iff₀ two_pos hk0]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h2 : 2 * (((k + 1) / 2 + 1 : ℕ) : ℝ) ≤ k + 3 := by
      exact_mod_cast (by omega : 2 * ((k + 1) / 2 + 1) ≤ k + 3)
    rw [div_le_iff₀ hk0]
    have h3 : (1 / 2 + 3 / 2 / (k : ℝ)) * k = k / 2 + 3 / 2 := by field_simp
    rw [h3]
    linarith

end Paper3
