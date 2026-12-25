module

public import Paper3RiffordArrival.Arrival
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Theorem 1.4: arithmetic progressions

Let `v₂, …, v_k` be an arithmetic progression with difference `d`, and put `l = v₁ / d`, `α = v₂ / d`.
At time `x / d` the slowest runner has phase `l x` and the others have the phases `(α + j) x`,
`0 ≤ j ≤ k - 2`. For `k ≥ 10` there is a common good `x > 0` with
`l x ≤ min (k / (k + 1)) (1 / 2 + 5 / k)`. Most cases use Lemma 2.6: at `x = M / q` all fast phases lie
in one translate of `ℤ / q`, and a small move clears this grid.

The speeds `1, 3, 4, …, k + 1` show that the supremum `P_k` over this class exceeds `k / (2 (k + 1))`,
so `P_k → 1 / 2`.
-/

public section
noncomputable section

namespace Paper3

local notation "dist₁ " x:max => ‖((x : ℝ) : UnitAddCircle)‖

/-! ### Lemma 2.6: clearing a grid -/

/-- A point at distance between `δ` and `1 / q - δ` from a point of `ℤ / q` is `δ`-far from `ℤ`. -/
theorem le_norm_grid {δ o : ℝ} {q : ℕ} (hq : 0 < q) (P : ℤ) (h : δ ≤ |o|) (h' : |o| ≤ 1 / q - δ) :
    δ ≤ dist₁ (P / q + o) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  refine le_norm_of_forall fun n => ?_
  have e : (P : ℝ) / q + o - n = ((P - q * n : ℤ) : ℝ) / q + o := by
    push_cast
    field_simp
    ring
  rw [e]
  by_cases h0 : P - q * n = 0
  · rwa [h0, Int.cast_zero, zero_div, zero_add]
  · have h1 : (1 : ℝ) ≤ |((P - q * n : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h2 : 1 / (q : ℝ) ≤ |((P - q * n : ℤ) : ℝ) / q| := by
      rw [abs_div, abs_of_pos hq0]
      gcongr
    have h3 := abs_sub_abs_le_abs_add (((P - q * n : ℤ) : ℝ) / q) o
    linarith

/-- **Lemma 2.6 (clearing a grid).** The fast phases are `(α + j) x`, `0 ≤ j ≤ K`, and the slow phase
is `l x`. -/
theorem clear_grid {K δ α l : ℝ} {M q : ℕ} (hδ : 0 < δ) (hl : 0 < l) (hlα : l < α) (hq : 0 < q)
    (hK : δ * (1 + K / α) ≤ 1 / q - δ) (h1 : 2 * δ ≤ l * M / q) (h2 : l * M / q ≤ 1 - 2 * δ) :
    ∃ x, 0 < x ∧ δ ≤ dist₁ (l * x) ∧ (∀ j : ℕ, (j : ℝ) ≤ K → δ ≤ dist₁ ((α + j) * x)) ∧
      |l * x - l * M / q| ≤ δ := by
  have hα : 0 < α := hl.trans hlα
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  -- it suffices to find `x` close to `M / q` at which the fast phases are clear
  suffices h : ∃ x, |l * x - l * M / q| ≤ δ ∧ ∀ j : ℕ, (j : ℝ) ≤ K → δ ≤ dist₁ ((α + j) * x) by
    obtain ⟨x, hx, hj⟩ := h
    have := abs_le.mp hx
    refine ⟨x, ?_, le_norm_coe 0 ?_ ?_, hj, hx⟩
    · by_contra! h0
      nlinarith
    · push_cast; linarith
    · push_cast; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = round (α * M) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (α * M - n) / q := ⟨_, rfl⟩
  have hθq : 2 * |θ| ≤ 1 / q := by
    rw [hθ, abs_div, abs_of_pos hq0, mul_div_assoc', div_le_div_iff_of_pos_right hq0, hn]
    linarith [abs_sub_round (α * M)]
  have hph : ∀ (j : ℕ) (x : ℝ), (α + j) * x =
      ((n + j * M : ℤ) : ℝ) / q + (θ + (α + j) * (x - M / q)) := by
    intro j x
    rw [hθ]
    push_cast
    field_simp
    ring
  rcases le_or_gt δ |θ| with h | h
  · refine ⟨M / q, by rw [mul_div_assoc, sub_self, abs_zero]; exact hδ.le, fun j _ => ?_⟩
    rw [hph, sub_self, mul_zero, add_zero]
    exact le_norm_grid hq _ h (by linarith)
  · obtain ⟨σ, hσ, hσθ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ θ = σ * |θ| := by
      rcases le_total 0 θ with h0 | h0
      · exact ⟨1, abs_one, by rw [abs_of_nonneg h0, one_mul]⟩
      · exact ⟨-1, by rw [abs_neg, abs_one], by rw [abs_of_nonpos h0]; ring⟩
    refine ⟨M / q + σ * ((δ - |θ|) / α), ?_, fun j hj => ?_⟩
    · have e : l * (M / q + σ * ((δ - |θ|) / α)) - l * M / q = σ * (l / α * (δ - |θ|)) := by
        field_simp
        ring
      rw [e, abs_mul, hσ, one_mul, abs_of_nonneg (by have := sub_nonneg.mpr h.le; positivity)]
      have h3 : l / α ≤ 1 := (div_le_one hα).mpr hlα.le
      calc l / α * (δ - |θ|) ≤ 1 * (δ - |θ|) := by gcongr
        _ ≤ δ := by linarith [abs_nonneg θ]
    · have e : θ + (α + j) * (M / q + σ * ((δ - |θ|) / α) - M / q) =
          σ * (δ + j / α * (δ - |θ|)) := by
        nth_rewrite 1 [hσθ]
        field_simp
        ring
      have h3 : 0 ≤ j / α * (δ - |θ|) := by have := sub_nonneg.mpr h.le; positivity
      have h4 : j / α * (δ - |θ|) ≤ K / α * δ := by
        have : 0 ≤ K := (Nat.cast_nonneg j).trans hj
        gcongr
        linarith [abs_nonneg θ]
      have h5 : |θ + (α + j) * (M / q + σ * ((δ - |θ|) / α) - M / q)| =
          δ + j / α * (δ - |θ|) := by
        rw [e, abs_mul, hσ, one_mul, abs_of_nonneg (by linarith)]
      rw [hph]
      exact le_norm_grid hq _ (by rw [h5]; linarith) (by rw [h5]; linarith)

/-! ### The four ranges of `l` -/

/-- There is a common good time `x` with `l x ≤ β`. -/
private def Early (k : ℕ) (α l β : ℝ) : Prop :=
  ∃ x, 0 < x ∧ 1 / ((k : ℝ) + 1) ≤ dist₁ (l * x) ∧
    (∀ j : ℕ, (j : ℝ) ≤ k - 2 → 1 / ((k : ℝ) + 1) ≤ dist₁ ((α + j) * x)) ∧ l * x ≤ β

private theorem Early.mono {k : ℕ} {α l β β' : ℝ} (h : Early k α l β) (hβ : β ≤ β') :
    Early k α l β' := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  exact ⟨x, h1, h2, h3, h4.trans hβ⟩

/-- Lemma 2.6 in terms of `Early`. -/
private theorem early_grid {k : ℕ} {α l δ : ℝ} (M q : ℕ) (hδ : δ = 1 / ((k : ℝ) + 1)) (hl : 0 < l)
    (hlα : l < α) (hq : 0 < q) (hK : δ * (1 + (k - 2) / α) ≤ 1 / q - δ) (h1 : 2 * δ ≤ l * M / q)
    (h2 : l * M / q ≤ 1 - 2 * δ) : Early k α l (l * M / q + δ) := by
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨x, h3, h4, h5, h6⟩ := clear_grid (K := k - 2) hδ0 hl hlα hq hK h1 h2
  refine ⟨x, h3, ?_, fun j hj => ?_, by linarith [(abs_le.mp h6).2]⟩ <;> rw [← hδ]
  exacts [h4, h5 j hj]

section

variable {k : ℕ} {α l δ : ℝ} (hk : 10 ≤ k) (hδ : δ = 1 / ((k : ℝ) + 1)) (hl : 0 < l) (hlα : l < α)
include hk hδ hl hlα

/-- **Lemma 2.7 (small `l`).** -/
private theorem early_small (h : l ≤ 1 / 2) : Early k α l (1 / 2 + δ) := by
  have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδk : δ * (k + 1) = 1 := by rw [hδ]; field_simp
  have hδ11 : δ ≤ 1 / 11 := by nlinarith
  have hα : 0 < α := hl.trans hlα
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  rcases le_or_gt ((k - 2 : ℝ) / (k - 1)) α with hα1 | hα1
  · -- a grid with `q = 1`
    have hcond : δ * (1 + (k - 2) / α) ≤ 1 / (1 : ℕ) - δ := by
      have h1 : (k - 2) / α ≤ k - 1 := by
        rw [div_le_iff₀ hα]
        rw [div_le_iff₀ hk1] at hα1
        linarith
      have h2 : δ * (1 + (k - 2) / α) ≤ δ * (1 + (k - 1)) := by gcongr
      push_cast
      linarith
    rcases le_or_gt (2 * δ) l with h2 | h2
    · refine (early_grid 1 1 hδ hl hlα one_pos hcond ?_ ?_).mono ?_ <;> push_cast <;> linarith
    · have h3 := Nat.le_ceil (2 * δ / l)
      have h4 := Nat.ceil_lt_add_one (show 0 ≤ 2 * δ / l by positivity)
      rw [div_le_iff₀ hl] at h3
      have h4 : l * (⌈2 * δ / l⌉₊ : ℝ) < 2 * δ + l := by
        have := mul_lt_mul_of_pos_left h4 hl
        have e : l * (2 * δ / l + 1) = 2 * δ + l := by field_simp
        linarith
      refine (early_grid ⌈2 * δ / l⌉₊ 1 hδ hl hlα one_pos hcond ?_ ?_).mono ?_ <;>
        rw [Nat.cast_one, div_one] <;> linarith
  · have hα2 : α < 1 - 1 / (k - 1) := by
      refine hα1.trans_eq ?_
      field_simp
      ring
    have h1 : δ < 1 / ((k : ℝ) - 1) := by
      rw [hδ]
      exact one_div_lt_one_div_of_lt hk1 (by linarith)
    rcases le_or_gt δ l with h2 | h2
    · -- at `x = 1` all fast phases are `α` modulo `1`
      refine ⟨1, one_pos, ?_, fun j _ => ?_, by linarith⟩
      · rw [← hδ]
        exact le_norm_coe 0 (by push_cast; linarith) (by push_cast; linarith)
      · rw [← hδ]
        exact le_norm_coe j (by push_cast; linarith) (by push_cast; linarith)
    · -- at `x = M` all fast phases are `M α` modulo `1`
      by_contra hno
      have hbad : ∀ M : ℕ, δ ≤ M * l → M * l ≤ 5 * δ → dist₁ (M * α) < δ := by
        intro M h3 h4
        by_contra! h5
        refine hno ⟨M, ?_, ?_, fun j _ => ?_, by linarith⟩
        · by_contra! h0
          nlinarith
        · rw [← hδ]
          exact le_norm_coe 0 (by push_cast; linarith) (by push_cast; linarith)
        · rw [← hδ]
          have e : (α + j) * (M : ℝ) = M * α + ((j * M : ℤ) : ℝ) := by push_cast; ring
          rw [e, AddCircle.coe_add]
          rwa [coe_intCast_eq_zero, add_zero]
      -- consecutive phases differ by a constant `κ` with `|κ| ≥ l`
      obtain ⟨κ, hκ⟩ : ∃ κ, κ = α - round α := ⟨_, rfl⟩
      have hκl : l ≤ |κ| := by
        rw [hκ]
        rcases le_or_gt (round α) 0 with h3 | h3
        · have : (round α : ℝ) ≤ 0 := by exact_mod_cast h3
          exact le_abs.mpr (Or.inl (by linarith))
        · have : (1 : ℝ) ≤ round α := by exact_mod_cast h3
          exact le_abs.mpr (Or.inr (by linarith))
      obtain ⟨A, hA⟩ : ∃ A, A = ⌈δ / l⌉₊ := ⟨_, rfl⟩
      obtain ⟨N, hN⟩ : ∃ N, N = ⌈2 * δ / l⌉₊ := ⟨_, rfl⟩
      have hA1 : δ ≤ A * l := by rw [hA, ← div_le_iff₀ hl]; exact Nat.le_ceil _
      have hA2 : A * l < δ + l := by
        have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ δ / l by positivity)) hl
        rw [← hA, add_mul, div_mul_cancel₀ _ hl.ne', one_mul] at this
        exact this
      have hN1 : 2 * δ ≤ N * l := by rw [hN, ← div_le_iff₀ hl]; exact Nat.le_ceil _
      have hN2 : N * l < 2 * δ + l := by
        have := mul_lt_mul_of_pos_right
          (Nat.ceil_lt_add_one (show 0 ≤ 2 * δ / l by positivity)) hl
        rw [← hN, add_mul, div_mul_cancel₀ _ hl.ne', one_mul] at this
        exact this
      obtain ⟨θ, hθ⟩ : ∃ θ, θ = A * α - round (A * α) := ⟨_, rfl⟩
      have hbad' : ∀ i : ℕ, i ≤ N → ∃ n : ℤ, |θ + i * κ - n| < δ := by
        intro i hi
        have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
        have h3 := hbad (A + i) (by push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hl.le])
          (by push_cast; nlinarith [mul_le_mul_of_nonneg_right hi' hl.le])
        rw [UnitAddCircle.norm_eq] at h3
        refine ⟨round (((A + i : ℕ) : ℝ) * α) - round (A * α) - i * round α, lt_of_eq_of_lt ?_ h3⟩
        rw [hθ, hκ]
        push_cast
        congr 1
        ring
      have hθδ : |θ| < δ := by
        rw [hθ, ← UnitAddCircle.norm_eq]
        exact hbad A hA1 (by linarith)
      have hκ2 : |κ| < 2 * δ := by
        obtain ⟨n, hn⟩ := hbad' 1 (by
          by_contra! h0
          have : N = 0 := by omega
          rw [this, Nat.cast_zero, zero_mul] at hN1
          linarith)
        have h3 : |κ| ≤ |κ - n| := by
          rw [hκ]
          have := round_le α (round α + n)
          push_cast at this
          rwa [← sub_sub] at this
        have h4 : κ - n = (θ + (1 : ℕ) * κ - n) - θ := by push_cast; ring
        rw [h4] at h3
        linarith [abs_sub (θ + (1 : ℕ) * κ - n) θ]
      have hind : ∀ i : ℕ, i ≤ N → |θ + i * κ| < δ := by
        intro i
        induction i with
        | zero => intro _; simpa using hθδ
        | succ i ih =>
          intro hi
          have h3 := ih (by omega)
          obtain ⟨n, hn⟩ := hbad' (i + 1) hi
          have h4 : |(n : ℝ)| < 1 := by
            have e : (n : ℝ) = (θ + i * κ) + κ - (θ + ((i + 1 : ℕ) : ℝ) * κ - n) := by
              push_cast
              ring
            rw [e]
            linarith [abs_sub ((θ + i * κ) + κ) (θ + ((i + 1 : ℕ) : ℝ) * κ - n),
              abs_add_le (θ + i * κ) κ]
          have h5 : n = 0 := by
            rw [← Int.abs_lt_one_iff]
            exact_mod_cast h4
          rwa [h5, Int.cast_zero, sub_zero] at hn
      have h3 := hind N le_rfl
      have h4 : N * |κ| < 2 * δ := by
        have e : N * |κ| = |(θ + N * κ) - θ| := by
          rw [add_sub_cancel_left, abs_mul, Nat.abs_cast]
        rw [e]
        linarith [abs_sub (θ + N * κ) θ]
      nlinarith [mul_le_mul_of_nonneg_left hκl (Nat.cast_nonneg (α := ℝ) N)]

/-- **Lemma 2.8 (large `l`).** -/
private theorem early_large (h : 1 + 4 / k ≤ l) (hα : k * (l - 1) + 2 < α) :
    Early k α l (min (1 - δ) (1 / 2 + 5 / k)) := by
  have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδk : δ * (k + 1) = 1 := by rw [hδ]; field_simp
  have hδ11 : δ ≤ 1 / 11 := by nlinarith
  have hα0 : 0 < α := hl.trans hlα
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / (k : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have huk : u * k = 1 := by rw [hu]; field_simp
  have hδu : δ ≤ u := by nlinarith
  have h4 : 4 / (k : ℝ) = 4 * u := by rw [hu]; ring
  have h5 : 5 / (k : ℝ) = 5 * u := by rw [hu]; ring
  rw [h4] at h
  rw [h5]
  -- the numbers for `10 ≤ k ≤ 16`
  have hsmall : k < 17 → 3 / 4 + δ ≤ min (1 - δ) (1 / 2 + 5 * u) := by
    intro hk17
    have hk16 : (k : ℝ) ≤ 16 := by exact_mod_cast (by omega : k ≤ 16)
    refine le_min (by linarith) ?_
    have h6 : 1 / 16 ≤ u := by nlinarith
    by_cases h7 : k = 16
    · have : (k : ℝ) = 16 := by exact_mod_cast h7
      rw [this] at huk hδk
      linarith
    · have hk15 : (k : ℝ) ≤ 15 := by exact_mod_cast (by omega : k ≤ 15)
      have h6 : 1 / 15 ≤ u := by nlinarith
      nlinarith
  rcases le_or_gt 3 l with h1 | h1
  · -- the phase of the second runner is brought to `δ`
    have h2 : 2 / 3 * (k * l) < α := by nlinarith
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌈α * δ / l - δ⌉ := ⟨_, rfl⟩
    have hn1 : α * δ / l - δ ≤ n := hn ▸ Int.le_ceil _
    have hn2 : (n : ℝ) < α * δ / l - δ + 1 := hn ▸ Int.ceil_lt_add_one _
    obtain ⟨x, hx⟩ : ∃ x, x = (n + δ) / α := ⟨_, rfl⟩
    have hαx : α * x = n + δ := by rw [hx]; field_simp
    have hlx1 : δ ≤ l * x := by
      have h3 : α * δ / l ≤ α * x := by linarith
      rw [mul_div_assoc] at h3
      have h3 := le_of_mul_le_mul_left h3 hα0
      rwa [div_le_iff₀ hl, mul_comm] at h3
    have hlx2 : l * x ≤ δ + 3 / 2 * u := by
      have h3 : α * x ≤ α * (δ / l) + 1 := by rw [← mul_div_assoc]; linarith
      have h4 : α * (l * x) ≤ α * δ + l := by
        calc α * (l * x) = l * (α * x) := by ring
          _ ≤ l * (α * (δ / l) + 1) := by gcongr
          _ = _ := by field_simp
      have h6 : l ≤ α * (3 / 2 * u) := by
        calc l = 2 / 3 * (k * l) * (3 / 2 * u) := by linear_combination (-l) * huk
          _ ≤ _ := by gcongr
      refine le_of_mul_le_mul_left ?_ hα0
      linarith
    have hx0 : 0 < x := by
      by_contra! h0
      nlinarith
    have h3x : 3 * x ≤ δ + 3 / 2 * u := by nlinarith
    have hkx : (k - 2) * x ≤ 1 - 2 * δ := by nlinarith
    refine ⟨x, hx0, ?_, fun j hj => ?_, le_min ?_ ?_⟩
    · rw [← hδ]
      exact le_norm_coe 0 (by push_cast; linarith) (by push_cast; nlinarith)
    · rw [← hδ, add_mul, hαx]
      have h7 : (j : ℝ) * x ≤ (k - 2) * x := by gcongr
      have h8 : 0 ≤ (j : ℝ) * x := by positivity
      exact le_norm_coe n (by linarith) (by linarith)
    · nlinarith
    · nlinarith
  rcases lt_or_ge l 2 with h2 | h2
  · have h6 : 6 ≤ α := by nlinarith
    have h7 : (k - 2) / α ≤ (k - 2) / 6 := by gcongr; linarith
    have h8 : δ * (1 + (k - 2) / α) ≤ δ * (1 + (k - 2) / 6) := by gcongr
    rcases le_or_gt 17 k with h9 | h9
    · have hk17 : (17 : ℝ) ≤ k := by exact_mod_cast h9
      refine (early_grid 1 4 hδ hl hlα (by norm_num) ?_ ?_ ?_).mono (le_min ?_ ?_) <;>
        push_cast <;> nlinarith
    · refine (early_grid 1 3 hδ hl hlα (by norm_num) ?_ ?_ ?_).mono
        (le_trans ?_ (hsmall h9)) <;> push_cast <;> nlinarith
  · have h6 : k + 2 ≤ α := by nlinarith
    have hk2 : (0 : ℝ) < k + 2 := by linarith
    have h7 : (k - 2) / α ≤ (k - 2) / (k + 2) := by gcongr; linarith
    have h8 : δ * (1 + (k - 2) / α) ≤ δ * (1 + (k - 2) / (k + 2)) := by gcongr
    have h10 : δ * (1 + (k - 2) / (k + 2)) + δ = (3 * k + 2) / ((k + 1) * (k + 2)) := by
      rw [hδ]
      field_simp
      ring
    rcases le_or_gt 17 k with h9 | h9
    · have hk17 : (17 : ℝ) ≤ k := by exact_mod_cast h9
      have h11 : (3 * k + 2) / ((k + 1) * (k + 2)) ≤ 1 / (6 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      refine (early_grid 1 6 hδ hl hlα (by norm_num) ?_ ?_ ?_).mono (le_min ?_ ?_) <;>
        push_cast <;> linarith
    · have h11 : (3 * k + 2) / ((k + 1) * (k + 2)) ≤ 1 / (4 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      refine (early_grid 1 4 hδ hl hlα (by norm_num) ?_ ?_ ?_).mono
        (le_trans ?_ (hsmall h9)) <;> push_cast <;> linarith

omit hk hδ hl hlα in
/-- `‖y / 2‖ ≥ ‖y‖ / 2`. -/
private theorem norm_half (y : ℝ) : dist₁ y / 2 ≤ dist₁ (y / 2) := by
  refine le_norm_of_forall fun n => ?_
  have h1 := norm_le_abs_sub y (2 * n)
  have h2 : y / 2 - n = (y - (2 * n : ℤ)) / 2 := by push_cast; ring
  rw [h2, abs_div, abs_two]
  linarith

/-- **Lemma 2.9 (middle `l`, away from integers).** -/
private theorem early_middle (h : 1 / 2 < l) (h' : l < 1 + 4 / k) (hα : k * (l - 1) + 2 < α)
    (hαn : 3 - 2 * δ ≤ α ∨ δ ≤ dist₁ α) : Early k α l (min (1 - δ) (1 / 2 + 5 / k)) := by
  have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδk : δ * (k + 1) = 1 := by rw [hδ]; field_simp
  have hδ11 : δ ≤ 1 / 11 := by nlinarith
  have hα0 : 0 < α := hl.trans hlα
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / (k : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have huk : u * k = 1 := by rw [hu]; field_simp
  have hδu : δ ≤ u := by nlinarith
  have hu10 : u ≤ 1 / 10 := by nlinarith
  have h4 : 4 / (k : ℝ) = 4 * u := by rw [hu]; ring
  have h5 : 5 / (k : ℝ) = 5 * u := by rw [hu]; ring
  rw [h4] at h'
  rw [h5]
  rcases le_or_gt (3 - 2 * δ) α with h1 | h1
  · have h2 : δ * (1 + (k - 2) / α) ≤ δ * (1 + (k - 2) / (3 - 2 * δ)) := by
      gcongr
      · linarith
      · linarith
    have h3 : δ * (1 + (k - 2) / (3 - 2 * δ)) ≤ 1 / 2 - δ := by
      have h6 : (0 : ℝ) < 3 - 2 * δ := by linarith
      have e : δ * (1 + (k - 2) / (3 - 2 * δ)) = δ + (1 - 3 * δ) / (3 - 2 * δ) := by
        have : δ * (k - 2) = 1 - 3 * δ := by linear_combination hδk
        rw [mul_add, mul_one, ← mul_div_assoc, this]
      rw [e]
      have : (1 - 3 * δ) / (3 - 2 * δ) ≤ 1 / 2 - 2 * δ := by
        rw [div_le_iff₀ h6]
        nlinarith
      linarith
    refine (early_grid 1 2 hδ hl hlα (by norm_num) ?_ ?_ ?_).mono (le_min ?_ ?_) <;>
      push_cast <;> linarith
  have hαn : δ ≤ dist₁ α := hαn.resolve_left (not_le.mpr h1)
  have hlu : l < 1 + u := by nlinarith
  rcases le_or_gt (2 * δ) (dist₁ α) with h2 | h2
  · -- `x = 1 / 2`
    refine ⟨1 / 2, by norm_num, ?_, fun j _ => ?_, le_min (by linarith) (by linarith)⟩
    · rw [← hδ]
      exact le_norm_coe 0 (by push_cast; linarith) (by push_cast; linarith)
    · rw [← hδ, mul_one_div]
      have h3 := norm_half (α + j)
      have h6 : dist₁ (α + j) = dist₁ α := by
        rw [AddCircle.coe_add, show (j : ℝ) = ((j : ℤ) : ℝ) by push_cast; rfl, coe_intCast_eq_zero,
          add_zero]
      rw [h6] at h3
      linarith
  · -- a small move away from `x = 1 / 2`
    obtain ⟨n, hn⟩ : ∃ n, n = round α := ⟨_, rfl⟩
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = α - n := ⟨_, rfl⟩
    rw [UnitAddCircle.norm_eq, ← hn, ← hθ] at hαn h2
    have hn1 : 1 ≤ n := by
      by_contra! h0
      have : (n : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.mp h0
      linarith [(abs_lt.mp h2).2]
    have hn2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn3 : n ≤ 2 := by
      by_contra! h0
      have : (3 : ℝ) ≤ n := by exact_mod_cast h0
      linarith [(abs_lt.mp h2).1]
    obtain ⟨σ, hσ, hσθ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ θ = σ * |θ| := by
      rcases le_total 0 θ with h0 | h0
      · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h0, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h0]; ring⟩
    have hθ2 : -(2 * δ) < θ := (abs_lt.mp h2).1
    have hθ3 : θ < 2 * δ := (abs_lt.mp h2).2
    have h2θ : 0 < 2 + θ := by linarith
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = (δ - |θ| / 2) / (2 + θ) := ⟨_, rfl⟩
    have hμ0 : 0 < μ := by rw [hμ]; exact div_pos (by linarith) h2θ
    have hμ1 : (2 + θ) * μ = δ - |θ| / 2 := by rw [hμ]; field_simp
    have hμδ : 2 * μ ≤ δ := by nlinarith
    have hslow : |l * (1 / 2 + σ * μ) - l / 2| ≤ δ := by
      have e : l * (1 / 2 + σ * μ) - l / 2 = σ * (l * μ) := by ring
      have : l * μ ≤ δ := by nlinarith
      have h0 : 0 < l * μ := by positivity
      rw [e, abs_le]
      rcases hσ with rfl | rfl <;> constructor <;> linarith
    have hslow := abs_le.mp hslow
    refine ⟨1 / 2 + σ * μ, ?_, ?_, fun j hj => ?_, le_min (by linarith) (by linarith)⟩
    · rcases hσ with rfl | rfl <;> linarith
    · rw [← hδ]
      exact le_norm_coe 0 (by push_cast; linarith) (by push_cast; linarith)
    · rw [← hδ]
      obtain ⟨i, hi⟩ : ∃ i : ℤ, i = n + j := ⟨_, rfl⟩
      have hij : (i : ℝ) = n + j := by rw [hi]; push_cast; rfl
      have hi1 : (1 : ℝ) ≤ i := by rw [hij]; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hik : (i : ℝ) ≤ k := by
        have : (n : ℝ) ≤ 2 := by exact_mod_cast hn3
        rw [hij]
        linarith
      obtain ⟨w, hw⟩ : ∃ w, w = |θ| / 2 + (i + θ) * μ := ⟨_, rfl⟩
      have e : (α + j) * (1 / 2 + σ * μ) = i / 2 + σ * w := by
        have e1 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
        rw [hw, hij, show α = n + θ by rw [hθ]; ring]
        linear_combination (1 / 2) * hσθ
      have hw0 : 0 ≤ w := by
        have : 0 < i + θ := by linarith
        rw [hw]
        positivity
      have hw1 : w ≤ 1 / 2 - δ := by
        have h3 : (i + θ) * μ ≤ (k + θ) * μ := by gcongr
        have h6 : w ≤ δ + (k - 2) * μ := by rw [hw]; linarith
        have h7 : (2 - 2 * δ) * μ ≤ δ / 2 := by
          have : (2 - 2 * δ) * μ ≤ (2 + θ) * μ := by gcongr; linarith
          linarith
        have h8 : (k - 2) * μ ≤ 1 / 4 := by
          have h9 : (k - 2) * ((2 - 2 * δ) * μ) ≤ (k - 2) * (δ / 2) := by gcongr; linarith
          have h10 : (k - 2) * (δ / 2) = (1 - 3 * δ) / 2 := by linear_combination hδk / 2
          refine le_of_mul_le_mul_left (a := 2 - 2 * δ) ?_ (by linarith)
          linarith
        linarith
      rw [e]
      rcases Int.even_or_odd' i with ⟨c, hc | hc⟩
      · -- even `i`: the phase is near an integer
        have hc' : (i : ℝ) = 2 * c := by rw [hc]; push_cast; rfl
        have hi2 : (2 : ℝ) ≤ i := by
          have : 2 ≤ i := by
            have : 1 ≤ i := by exact_mod_cast hi1
            omega
          exact_mod_cast this
        have hw2 : δ ≤ w := by
          have : (2 + θ) * μ ≤ (i + θ) * μ := by gcongr
          rw [hw]
          linarith
        rw [hc', mul_div_cancel_left₀ _ two_ne_zero]
        rcases hσ with rfl | rfl
        · exact le_norm_coe c (by linarith) (by linarith)
        · exact le_norm_coe (c - 1) (by push_cast; linarith) (by push_cast; linarith)
      · -- odd `i`: the phase is near a half-integer
        have hc' : (i : ℝ) = 2 * c + 1 := by rw [hc]; push_cast; rfl
        have : (i : ℝ) / 2 = c + 1 / 2 := by rw [hc']; ring
        rw [this]
        rcases hσ with rfl | rfl <;> exact le_norm_coe c (by linarith) (by linarith)

/-! ### Near integers -/

omit hk hδ hl hlα in
/-- An integer close to `D / 2` that is invertible modulo `D`, with its inverse in the first or in the
second half of `[0, D]`. -/
private theorem exists_unit {D : ℤ} (hD : 11 ≤ D) (p : Prop) : ∃ u u' m : ℤ, u * u' = 1 + D * m ∧
    D - 4 ≤ 2 * u ∧ 2 * u ≤ D + 4 ∧ 0 < u' ∧ u' < D ∧ (p → 2 * u' ≤ D) ∧ (¬p → D ≤ 2 * u') := by
  -- some inverse
  obtain ⟨u, a, b, hab, h1, h2⟩ : ∃ u a b : ℤ, u * a = 1 + D * b ∧ D - 4 ≤ 2 * u ∧ 2 * u ≤ D + 4 := by
    have h4 : D % 4 = 0 ∨ D % 4 = 1 ∨ D % 4 = 2 ∨ D % 4 = 3 := by omega
    obtain ⟨c, hc⟩ : ∃ c, c = D / 4 := ⟨_, rfl⟩
    rcases h4 with h | h | h | h
    · refine ⟨2 * c + 1, 2 * c + 1, c + 1, ?_, by omega, by omega⟩
      rw [show D = 4 * c by omega]; ring
    · refine ⟨2 * c + 1, 2, 1, ?_, by omega, by omega⟩
      rw [show D = 4 * c + 1 by omega]; ring
    · refine ⟨2 * c + 3, 2 * c + 3 - 2 * ((c + 1) ^ 2 + (c + 1)), -((c + 1) ^ 2 + (c + 1)), ?_,
        by omega, by omega⟩
      rw [show D = 4 * c + 2 by omega]; ring
    · refine ⟨2 * c + 2, 2, 1, ?_, by omega, by omega⟩
      rw [show D = 4 * c + 3 by omega]; ring
  -- its residue
  have h3 : u * (a % D) = 1 + D * (b - u * (a / D)) := by
    have := Int.emod_add_mul_ediv a D
    linear_combination hab + u * this
  have h4 := Int.emod_nonneg a (show D ≠ 0 by omega)
  have h5 := Int.emod_lt_of_pos a (show 0 < D by omega)
  have h6 : a % D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h3
    have h7 : D ∣ 1 := ⟨-(b - u * (a / D)), by linarith⟩
    have := Int.le_of_dvd one_pos h7
    omega
  generalize a % D = u' at h3 h4 h5 h6
  generalize b - u * (a / D) = m at h3
  -- the other member of the pair
  by_cases hp : (p → 2 * u' ≤ D) ∧ (¬p → D ≤ 2 * u')
  · exact ⟨u, u', m, h3, h1, h2, by omega, h5, hp⟩
  · refine ⟨D - u, D - u', D - u - u' + m, by linear_combination h3, by omega, by omega, by omega,
      by omega, fun h => ?_, fun h => ?_⟩
    · by_contra h0
      exact hp ⟨fun _ => by omega, fun h' => absurd h h'⟩
    · by_contra h0
      exact hp ⟨fun h' => absurd h' h, fun _ => by omega⟩

omit hk hδ hl hlα in
/-- Equation (2.12): at `x = u / (D + 2 θ)` the phase `(i + θ) x` differs from `i u / D` by
`(1 - 2 i / D) θ x`. -/
private theorem phase_near {θ x : ℝ} {u u' m i : ℤ} (hδ0 : 0 < δ) (hδk : δ * (k + 1) = 1)
    (hδ4 : 4 * δ ≤ 1) (h2 : |θ| < δ) (hx0 : 0 < x) (hx1 : x < 1) (hxu : x * (k + 1 + 2 * θ) = u)
    (hu : u * u' = 1 + (k + 1) * m) (hu3 : 0 < u') (hu4 : u' < k + 1)
    (hu5 : 0 ≤ θ → 2 * u' ≤ k + 1) (hu6 : ¬0 ≤ θ → (k + 1 : ℤ) ≤ 2 * u') (hi1 : 1 ≤ i)
    (hik : i ≤ k) : δ ≤ dist₁ ((i + θ) * x) := by
  have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
  obtain ⟨e, he⟩ : ∃ e, e = (1 - 2 * i * δ) * (θ * x) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = i * u / (k + 1) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = i * u % (k + 1) := ⟨_, rfl⟩
  have hiu : r + (k + 1) * q = i * u := by rw [hr, hq]; exact Int.emod_add_mul_ediv _ _
  have hr0 : 0 ≤ r := hr ▸ Int.emod_nonneg _ (by omega)
  have hrk : r < k + 1 := hr ▸ Int.emod_lt_of_pos _ (by omega)
  have hiu' : (r : ℝ) + (k + 1) * q = i * u := by exact_mod_cast hiu
  have hphase : (i + θ) * x = q + r * δ + e := by
    rw [he]
    linear_combination i * δ * hxu - δ * hiu' - (i * x - q) * hδk
  have habs : |1 - 2 * i * δ| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hθx : |θ * x| < δ := by
    rw [abs_mul, abs_of_pos hx0]
    nlinarith [abs_nonneg θ]
  have heδ : |e| < δ := by
    rw [he, abs_mul]
    nlinarith [abs_nonneg (θ * x), abs_nonneg (1 - 2 * i * δ)]
  have heδ' := abs_lt.mp heδ
  -- `D` divides no positive integer below `D`
  have hdvd : ∀ y c : ℤ, y = (k + 1) * c → -(k + 1 : ℤ) < y → y < k + 1 → y = 0 := by
    intro y c hy h3 h4
    have h5 : c < 1 := by
      by_contra! h0
      nlinarith
    have h6 : -1 < c := by
      by_contra! h0
      nlinarith
    rw [hy, show c = 0 by omega, mul_zero]
  have hsign : 0 ≤ (1 - 2 * u' * δ) * (θ * x) := by
    rcases le_or_gt 0 θ with h0 | h0
    · have : 2 * (u' : ℝ) ≤ k + 1 := by exact_mod_cast hu5 h0
      have : 0 ≤ 1 - 2 * u' * δ := by nlinarith
      positivity
    · have : (k : ℝ) + 1 ≤ 2 * u' := by exact_mod_cast hu6 (not_le.mpr h0)
      have : 1 - 2 * u' * δ ≤ 0 := by nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos this (mul_nonpos_of_nonpos_of_nonneg h0.le hx0.le)
  rw [hphase]
  have hr1 : r ≠ 0 := by
    intro h0
    have := hdvd i (q * u' - i * m) (by linear_combination -i * hu - u' * hiu + u' * h0) (by omega)
      (by omega)
    omega
  by_cases hr2 : r = 1
  · have h3 := hdvd (i - u') (q * u' - i * m)
      (by linear_combination -i * hu - u' * hiu + u' * hr2) (by omega) (by omega)
    have h4 : (i : ℝ) = u' := by exact_mod_cast (by omega : i = u')
    rw [← h4] at hsign
    rw [hr2, Int.cast_one, one_mul]
    exact le_norm_coe q (by linarith) (by linarith)
  by_cases hr3 : r = k
  · have h3 := hdvd (i + u' - (k + 1)) (q * u' + u' - i * m - 1)
      (by linear_combination -i * hu - u' * hiu + u' * hr3) (by omega) (by omega)
    have h4 : (i : ℝ) = k + 1 - u' := by exact_mod_cast (by omega : i = k + 1 - u')
    have h5 : e = -((1 - 2 * u' * δ) * (θ * x)) := by
      rw [he, h4]
      linear_combination (-2 * (θ * x)) * hδk
    have h6 : (r : ℝ) = k := by exact_mod_cast hr3
    rw [h6]
    exact le_norm_coe q (by nlinarith) (by nlinarith)
  · have h3 : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
    have h4 : (r : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : r + 1 ≤ k)
    exact le_norm_coe q (by nlinarith) (by nlinarith)

/-- **Lemma 2.10 (near integers).** -/
private theorem early_near (h : 1 / 2 < l) (hα : k * (l - 1) + 2 < α) (h1 : α < 3 - 2 * δ)
    (h2 : dist₁ α < δ) : Early k α l (min (1 - δ) (1 / 2 + 5 / k)) := by
  have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδk : δ * (k + 1) = 1 := by rw [hδ]; field_simp
  have hδ11 : δ ≤ 1 / 11 := by nlinarith
  have hα0 : 0 < α := hl.trans hlα
  have hD0 : (0 : ℝ) < k + 1 := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = round α := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = α - n := ⟨_, rfl⟩
  rw [UnitAddCircle.norm_eq, ← hn, ← hθ] at h2
  have h2' := abs_lt.mp h2
  have hn1 : 1 ≤ n := by
    by_contra! h0
    have : (n : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.mp h0
    linarith
  have hn3 : n ≤ 2 := by
    by_contra! h0
    have : (3 : ℝ) ≤ n := by exact_mod_cast h0
    linarith
  obtain ⟨u, u', m, hu, hu1, hu2, hu3, hu4, hu5, hu6⟩ :=
    exists_unit (D := k + 1) (by omega) (0 ≤ θ)
  have hu1' : (k : ℝ) + 1 - 4 ≤ 2 * u := by exact_mod_cast hu1
  have hu2' : 2 * (u : ℝ) ≤ k + 1 + 4 := by exact_mod_cast hu2
  have hDθ : 0 < k + 1 + 2 * θ := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = u / (k + 1 + 2 * θ) := ⟨_, rfl⟩
  have hxu : x * (k + 1 + 2 * θ) = u := by rw [hx]; field_simp
  have hx0 : 0 < x := by rw [hx]; exact div_pos (by linarith) hDθ
  have hx1 : x < 1 := by rw [hx, div_lt_one hDθ]; linarith
  -- the slow phase
  have hlow : δ ≤ l * x := by
    have h3 : 2 * δ ≤ x := by
      rw [hx, le_div_iff₀ hDθ]
      nlinarith
    nlinarith
  have hup : l * x ≤ (k + 1) ^ 2 * (k + 5) / (2 * k * ((k + 1) ^ 2 - 2)) := by
    have h3 : l < (k + 1) / k := by
      rw [lt_div_iff₀ hk0]
      linarith
    have h4 : x ≤ (k + 5) / (2 * (k + 1 - 2 * δ)) := by
      rw [hx, div_le_div_iff₀ hDθ (by linarith)]
      have : 0 < k + 1 - 2 * δ := by linarith
      calc (u : ℝ) * (2 * (k + 1 - 2 * δ)) = 2 * u * (k + 1 - 2 * δ) := by ring
        _ ≤ (k + 5) * (k + 1 + 2 * θ) := by gcongr <;> linarith
    have h5 : k + 1 - 2 * δ = ((k + 1) ^ 2 - 2) / (k + 1) := by
      rw [hδ]
      field_simp
    have h6 : 0 < ((k : ℝ) + 1) ^ 2 - 2 := by nlinarith
    calc l * x ≤ (k + 1) / k * ((k + 5) / (2 * (k + 1 - 2 * δ))) := by gcongr
      _ = _ := by rw [h5]; field_simp
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = k - 10 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have hks : (k : ℝ) = s + 10 := by linarith
  have hup1 : l * x ≤ 1 - δ := by
    refine hup.trans ?_
    have e : 1 - δ = k / (k + 1) := by rw [hδ]; field_simp; ring
    rw [e, hks, div_le_div_iff₀ (by ring_nf; positivity) (by positivity), ← sub_nonneg]
    ring_nf
    positivity
  have hup2 : l * x ≤ 1 / 2 + 5 / k := by
    refine hup.trans ?_
    have e : 1 / 2 + 5 / (k : ℝ) = (k + 10) / (2 * k) := by field_simp; ring
    rw [e, hks, div_le_div_iff₀ (by ring_nf; positivity) (by positivity), ← sub_nonneg]
    ring_nf
    positivity
  refine ⟨x, hx0, ?_, fun j hj => ?_, le_min hup1 hup2⟩
  · rw [← hδ]
    exact le_norm_coe 0 (by push_cast; linarith) (by push_cast; linarith)
  -- the fast phases
  rw [← hδ, show (α + j) * x = (((n + j : ℤ) : ℝ) + θ) * x by rw [hθ]; push_cast; ring]
  have hjk : j + 2 ≤ k := by
    have : (j : ℝ) + 2 ≤ k := by linarith
    exact_mod_cast this
  exact phase_near hδ0 hδk (by linarith) h2 hx0 hx1 hxu hu hu3 hu4 hu5 hu6 (by omega) (by omega)

/-- Every progression has a good time by `min (1 - δ) (1 / 2 + 5 / k)`. -/
private theorem early_progression : Early k α l (min (1 - δ) (1 / 2 + 5 / k)) := by
  have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδk : δ * (k + 1) = 1 := by rw [hδ]; field_simp
  have hδ11 : δ ≤ 1 / 11 := by nlinarith
  have h5 : δ ≤ 5 / k := by
    rw [le_div_iff₀ hk0]
    linarith
  rcases le_or_gt α (k * (l - 1) + 2) with hα | hα
  · -- `v_k ≤ k v₁`
    refine ⟨δ / l, by positivity, ?_, fun j hj => ?_, ?_⟩
    · rw [← hδ, mul_div_cancel₀ _ hl.ne']
      exact le_norm_coe 0 (by push_cast; linarith) (by push_cast; linarith)
    · rw [← hδ]
      have h1 : 1 ≤ (α + j) / l := by
        rw [one_le_div hl]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have h2 : (α + j) / l ≤ k := by
        rw [div_le_iff₀ hl]
        linarith
      rw [show (α + j) * (δ / l) = (α + j) / l * δ by ring]
      exact le_norm_coe 0 (by push_cast; nlinarith) (by push_cast; nlinarith)
    · rw [mul_div_cancel₀ _ hl.ne']
      exact le_min (by linarith) (by linarith)
  rcases le_or_gt l (1 / 2) with h1 | h1
  · exact (early_small hk hδ hl hlα h1).mono (le_min (by linarith) (by linarith))
  rcases le_or_gt (1 + 4 / k : ℝ) l with h2 | h2
  · exact early_large hk hδ hl hlα h2 hα
  by_cases h3 : 3 - 2 * δ ≤ α ∨ δ ≤ dist₁ α
  · exact early_middle hk hδ hl hlα h1 h2 hα h3
  · rw [not_or, not_le, not_le] at h3
    exact early_near hk hδ hl hlα h1 hα h3.1 h3.2

end

/-! ### Theorem 1.4 -/

/-- All speeds but the slowest form an arithmetic progression. -/
@[expose] def IsProgression {k : ℕ} [NeZero k] (v : Fin k → ℝ) : Prop :=
  ∃ a d : ℝ, ∀ i : Fin k, i ≠ 0 → v i = a + i * d

/-- `P_k`, the supremum of `τ` over all speeds with `v₂, …, v_k` in arithmetic progression. -/
@[expose] def P (k : ℕ) [NeZero k] : EReal :=
  ⨆ (v : Fin k → ℝ) (_ : IsSpeeds v) (_ : IsProgression v), tau v

/-- The supremum over the integer speeds in this class. -/
@[expose] def PInt (k : ℕ) [NeZero k] : EReal :=
  ⨆ (v : Fin k → ℕ) (_ : IsSpeeds fun i => (v i : ℝ)) (_ : IsProgression fun i => (v i : ℝ)),
    tau fun i => (v i : ℝ)

variable {k : ℕ} [NeZero k]

/-- **Theorem 1.4 (arithmetic progression barrier).** If `k ≥ 10` and `v₂, …, v_k` is an arithmetic
progression, then `τ(v) ≤ min (k / (k + 1)) (1 / 2 + 5 / k)`. In particular `v` is not late. -/
theorem ap_barrier {v : Fin k → ℝ} (hk : 10 ≤ k) (hv : IsSpeeds v) (hp : IsProgression v) :
    tau v ≤ ((min ((k : ℝ) / (k + 1)) (1 / 2 + 5 / k) : ℝ) : EReal) := by
  obtain ⟨a, d, hp⟩ := hp
  have h1 := hp ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  have h2 := hp ⟨2, by omega⟩ (by simp [Fin.ext_iff])
  have h01 : v 0 < v ⟨1, by omega⟩ := hv.2 (by simp [Fin.lt_def])
  have h12 : v ⟨1, by omega⟩ < v ⟨2, by omega⟩ := hv.2 (by simp [Fin.lt_def])
  push_cast at h1 h2
  have hd : 0 < d := by linarith
  obtain ⟨x, hx, h3, h4, h5⟩ := early_progression (l := v 0 / d) (α := (a + d) / d) hk rfl
    (div_pos hv.1 hd) (by gcongr; linarith)
  have hb : 1 - 1 / ((k : ℝ) + 1) = k / (k + 1) := by field_simp; ring
  rw [hb] at h5
  refine (iInf₂_le (v 0 * (x / d)) ⟨x / d, ⟨by positivity, fun i => ?_⟩, rfl⟩).trans
    (EReal.coe_le_coe_iff.mpr (le_of_eq_of_le (by ring) h5))
  by_cases hi : i = 0
  · rw [hi]
    rwa [show v 0 / d * x = v 0 * (x / d) by ring] at h3
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (i : ℕ) = j + 1 :=
      Nat.exists_eq_add_one_of_ne_zero fun h => hi (Fin.ext (by simpa using h))
    have hjk : (j : ℝ) ≤ k - 2 := by
      have : j + 2 ≤ k := by omega
      have : (j : ℝ) + 2 ≤ k := by exact_mod_cast this
      linarith
    have := h4 j hjk
    rw [hp i hi, hj]
    rwa [show ((a + d) / d + j) * x = (a + ((j + 1 : ℕ) : ℝ) * d) * (x / d) by
      push_cast; field_simp; ring] at this

/-- The speeds `1, 3, 4, …, k + 1`. -/
@[expose] def apSpeeds (k : ℕ) [NeZero k] (i : Fin k) : ℕ := if i = 0 then 1 else i + 2

theorem isSpeeds_apSpeeds : IsSpeeds fun i => (apSpeeds k i : ℝ) := by
  refine ⟨by simp [apSpeeds], fun i j hij => ?_⟩
  have : (i : ℕ) < j := hij
  have hj : j ≠ 0 := Fin.pos_iff_ne_zero.mp ((Fin.zero_le i).trans_lt hij)
  simp only [apSpeeds, ite_eq_right hj, Nat.cast_lt]
  split_ifs <;> omega

theorem isProgression_apSpeeds : IsProgression fun i => (apSpeeds k i : ℝ) :=
  ⟨2, 1, fun i hi => by simp only [apSpeeds, ite_eq_right hi]; push_cast; ring⟩

/-- The speeds `1, 3, 4, …, k + 1` arrive after `k / (2 (k + 1))`. -/
theorem lt_tau_apSpeeds : (((k : ℝ) / (2 * (k + 1)) : ℝ) : EReal) <
    tau fun i => (apSpeeds k i : ℝ) := by
  have h0 : (apSpeeds k 0 : ℝ) = 1 := by simp [apSpeeds]
  refine lt_tau isSpeeds_apSpeeds.1 fun x hx => ?_
  have hx1 := le_of_mem_arrivals isSpeeds_apSpeeds.1 hx
  obtain ⟨t, ⟨ht, hc⟩, rfl⟩ := hx
  beta_reduce at hx1 ⊢
  rw [h0, one_mul] at hx1 ⊢
  by_contra! hlt
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  obtain ⟨n, i, hi, hik, h⟩ := Real.exists_int_int_abs_mul_sub_le t (Nat.succ_pos k)
  have h1 : dist₁ (i * t) < 1 / ((k : ℝ) + 1) := by
    refine (norm_le_abs_sub _ n).trans_lt (h.trans_lt ?_)
    push_cast
    gcongr
    linarith
  refine absurd h1 (not_lt.mpr ?_)
  rcases (by omega : i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | h3
  · have := hc 0
    beta_reduce at this
    rw [h0] at this
    rwa [Int.cast_one]
  · have h2 : 2 * t ≤ 1 - 1 / ((k : ℝ) + 1) := by
      calc 2 * t ≤ 2 * (k / (2 * (k + 1))) := by gcongr
        _ = _ := by field_simp; ring
    refine le_norm_coe 0 ?_ ?_ <;> push_cast <;> linarith
  · have h2 := hc ⟨(i - 2).toNat, by push_cast at hik; omega⟩
    have h4 : ((apSpeeds k ⟨(i - 2).toNat, by push_cast at hik; omega⟩ : ℕ) : ℤ) = i := by
      rw [apSpeeds, ite_eq_right (by simp only [Fin.ext_iff, Fin.val_zero]; omega)]
      push_cast
      omega
    have h5 : ((apSpeeds k ⟨(i - 2).toNat, by push_cast at hik; omega⟩ : ℕ) : ℝ) = i := by
      exact_mod_cast congrArg (Int.cast (R := ℝ)) h4
    beta_reduce at h2
    rwa [h5] at h2

/-- **Theorem 1.4, the lower bound**, already for integer speeds: `P_k > k / (2 (k + 1))`. -/
theorem lt_PInt (k : ℕ) [NeZero k] : (((k : ℝ) / (2 * (k + 1)) : ℝ) : EReal) < PInt k :=
  lt_tau_apSpeeds.trans_le
    (le_iSup_of_le (apSpeeds k) (le_iSup₂_of_le isSpeeds_apSpeeds isProgression_apSpeeds le_rfl))

theorem PInt_le_P (k : ℕ) [NeZero k] : PInt k ≤ P k :=
  iSup_le fun v => iSup₂_le fun hv hp =>
    le_iSup_of_le (fun i => (v i : ℝ)) (le_iSup₂_of_le hv hp le_rfl)

theorem lt_P (k : ℕ) [NeZero k] : (((k : ℝ) / (2 * (k + 1)) : ℝ) : EReal) < P k :=
  (lt_PInt k).trans_le (PInt_le_P k)

theorem P_le (hk : 10 ≤ k) : P k ≤ ((min ((k : ℝ) / (k + 1)) (1 / 2 + 5 / k) : ℝ) : EReal) :=
  iSup_le fun _ => iSup₂_le fun hv hp => ap_barrier hk hv hp

open Filter Topology in
private theorem tendsto_of_bounds {f : ℕ → EReal}
    (h : ∀ n : ℕ, ((((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) + 1)) : ℝ) : EReal) ≤ f n)
    (h' : ∀ n : ℕ, 10 ≤ n + 1 → f n ≤ ((1 / 2 + 5 / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal)) :
    Tendsto f atTop (𝓝 ((1 / 2 : ℝ) : EReal)) := by
  have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((continuous_coe_real_ereal.tendsto _).comp ?_) ((continuous_coe_real_ereal.tendsto _).comp ?_)
    (Eventually.of_forall h) (eventually_atTop.mpr ⟨9, fun n hn => h' n (by omega)⟩)
  · have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / 2 - 1 / 2 * (((n + 1 : ℕ) : ℝ) + 1)⁻¹) atTop
        (𝓝 (1 / 2 - 1 / 2 * 0)) :=
      ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 h1)).const_mul _).const_sub _
    rw [mul_zero, sub_zero] at h2
    refine h2.congr fun n => ?_
    field_simp
    ring
  · have h2 := (h1.const_div_atTop 5).const_add (1 / 2 : ℝ)
    rwa [add_zero] at h2

open Filter Topology in
/-- **Theorem 1.4, the limit**: `P_k → 1 / 2` as `k → ∞`. -/
theorem tendsto_P : Tendsto (fun n : ℕ => P (n + 1)) atTop (𝓝 ((1 / 2 : ℝ) : EReal)) :=
  tendsto_of_bounds (fun n => (lt_P (n + 1)).le) fun _ hn =>
    (P_le hn).trans (EReal.coe_le_coe_iff.mpr (min_le_right _ _))

open Filter Topology in
/-- **Theorem 1.4, the limit for integer speeds.** -/
theorem tendsto_PInt : Tendsto (fun n : ℕ => PInt (n + 1)) atTop (𝓝 ((1 / 2 : ℝ) : EReal)) :=
  tendsto_of_bounds (fun n => (lt_PInt (n + 1)).le) fun n hn =>
    ((PInt_le_P (n + 1)).trans (P_le hn)).trans (EReal.coe_le_coe_iff.mpr (min_le_right _ _))

end Paper3
