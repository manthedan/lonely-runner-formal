module

public import Paper1FourierCertificates.HarmonicTaper
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Theorem 1.3 (i) and Theorem 1.1 (ii): the upper bound `(1 + ε) m / log m`

Section 5.2 applies Proposition 5.3 with `D = M = ⌊m / log² m⌋` and
`B = ⌈(1 + ε/2) m / (2 log m)⌉`. Here every asymptotic statement of that section is an explicit
inequality under the lower bounds on `log m` collected in `Taper.Large`, and `Taper.eventually_large`
shows that these hold for all large `m`. -/

@[expose] public section
noncomputable section

namespace Paper1

open Finset Filter
open scoped ENNReal

/-! ### Least costs as extended reals -/

/-- A bound on an extended natural number by a real number is a bound on a natural number. -/
theorem ereal_le_of_nat {x : ℕ∞} {d : ℕ} {y : ℝ} (hx : x ≤ d) (hy : (d : ℝ) ≤ y) :
    ((x : ℝ≥0∞) : EReal) ≤ (y : EReal) := by
  have h : (x : ℝ≥0∞) ≤ ((d : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.mpr hx
  refine (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h).trans ?_
  rw [ENat.toENNReal_coe, ENNReal.toEReal_natCast, ← EReal.coe_natCast]
  exact EReal.coe_le_coe_iff.mpr hy

namespace Taper

variable {m : ℕ}

/-! ### The parameters -/

/-- `D = M = ⌊m / log² m⌋`. -/
def parD (m : ℕ) : ℕ := ⌊(m : ℝ) / Real.log m ^ 2⌋₊

/-- `B = ⌈(1 + ε/2) m / (2 log m)⌉`. -/
def parB (ε : ℝ) (m : ℕ) : ℕ := ⌈(1 + ε / 2) * (m / (2 * Real.log m))⌉₊

/-- What Section 5.2 uses about the size of `m`, in terms of `log m`. -/
structure Large (c ε : ℝ) (m : ℕ) : Prop where
  one_le : 1 ≤ Real.log m
  sq_le : Real.log m ^ 2 ≤ m
  loglog : 2 * Real.log (Real.log m) ≤ ε / (4 + ε) * Real.log m
  loglog' : 2 * Real.log (Real.log m) ≤ Real.log m / 2
  slab_min : 8 * c ^ 2 ≤ Real.log m ^ 4
  slab_cst : 20 * (2 + ε) * c ^ 2 ≤ Real.log m ^ 3
  gap : 2048 < ε ^ 2 * Real.log m ^ 2
  cost_le : 2 ≤ ε * Real.log m

theorem H_eq_harmonic (D : ℕ) : H D = harmonic D := by
  simp only [H, harmonic_eq_sum_Icc, one_div]

theorem one_le_Omega (D : ℕ) : 1 ≤ Omega D := by
  rw [Omega]
  exact le_add_of_nonneg_right (by positivity)

variable {c ε : ℝ}

theorem Large.pos (h : Large c ε m) : 0 < (m : ℝ) :=
  lt_of_lt_of_le (by nlinarith [h.one_le]) h.sq_le

theorem Large.parD_pos (h : Large c ε m) : 1 ≤ parD m := by
  have hL : 0 < Real.log m := one_pos.trans_le h.one_le
  rw [parD, Nat.one_le_floor_iff, one_le_div (by positivity)]
  exact h.sq_le

theorem parD_le (m : ℕ) : (parD m : ℝ) ≤ m / Real.log m ^ 2 := Nat.floor_le (by positivity)

/-- `H_D ≥ log m - 2 log log m`. -/
theorem Large.H_ge (h : Large c ε m) :
    Real.log m - 2 * Real.log (Real.log m) ≤ H (parD m) := by
  have hL : 0 < Real.log m := one_pos.trans_le h.one_le
  have e : Real.log m - 2 * Real.log (Real.log m) = Real.log (m / Real.log m ^ 2) := by
    rw [Real.log_div h.pos.ne' (by positivity), Real.log_pow]; push_cast; rfl
  rw [e, H_eq_harmonic, parD]
  exact log_le_harmonic_floor _ (by positivity)

theorem Large.H_ge_half (h : Large c ε m) : Real.log m / 2 ≤ H (parD m) := by
  linarith [h.H_ge, h.loglog']

theorem Large.H_ge' (h : Large c ε m) (hε : 0 < ε) :
    4 / (4 + ε) * Real.log m ≤ H (parD m) := by
  have : 4 / (4 + ε) * Real.log m = Real.log m - ε / (4 + ε) * Real.log m := by
    field_simp; ring
  linarith [h.H_ge, h.loglog]

/-- `Γ ≥ (ε / 8) m / log m`. -/
theorem Large.Gam_ge (h : Large c ε m) (hε : 0 < ε) :
    ε / 8 * (m / Real.log m) ≤ Gam m (parD m) (parB ε m) := by
  have hL : 0 < Real.log m := one_pos.trans_le h.one_le
  have hm := h.pos
  have hH := h.H_ge' hε
  have hH0 : 0 < 4 / (4 + ε) * Real.log m := by positivity
  have hO : (1 : ℝ) ≤ Omega (parD m) := by exact_mod_cast one_le_Omega _
  have hB : (1 + ε / 2) * (m / (2 * Real.log m)) ≤ parB ε m := Nat.le_ceil _
  have h1 : (m : ℝ) / (2 * H (parD m) * Omega (parD m)) ≤
      m / (2 * (4 / (4 + ε) * Real.log m) * 1) := by
    refine div_le_div_of_nonneg_left hm.le (by positivity) ?_
    exact mul_le_mul (by linarith) hO zero_le_one (by linarith)
  have h2 : (1 + ε / 2) * (m / (2 * Real.log m)) - m / (2 * (4 / (4 + ε) * Real.log m) * 1) =
      ε / 8 * (m / Real.log m) := by
    field_simp; ring
  rw [Gam]
  push_cast
  linarith

/-- `B ≤ (2 + ε) m / log m`. -/
theorem Large.parB_le (h : Large c ε m) (hε : 0 < ε) :
    (parB ε m : ℝ) ≤ (2 + ε) * (m / Real.log m) := by
  have hL : 0 < Real.log m := one_pos.trans_le h.one_le
  have hm := h.pos
  have h1 : 1 ≤ (m : ℝ) / Real.log m := by
    rw [one_le_div hL]
    nlinarith [h.one_le, h.sq_le]
  have h2 := (Nat.ceil_lt_add_one (a := (1 + ε / 2) * (m / (2 * Real.log m)))
    (by positivity)).le
  have h3 : (1 + ε / 2) * (m / (2 * Real.log m)) = (1 / 2 + ε / 4) * (m / Real.log m) := by
    field_simp; ring
  rw [parB]
  nlinarith

/-- `r² ≤ c² / m²`. -/
theorem sq_radius_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ c / m) : ρ ^ 2 ≤ c ^ 2 / m ^ 2 := by
  rw [← div_pow]; exact pow_le_pow_left₀ h0 h1 2

/-- `ϖᵢ ≥ 1/2`. -/
theorem Large.slabMinR_ge (h : Large c ε m) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ c / m) :
    1 / 2 ≤ slabMinR (parD m) ρ := by
  have hL : 0 < Real.log m := one_pos.trans_le h.one_le
  have hm := h.pos
  have hD : (parD m : ℝ) ^ 2 ≤ (m / Real.log m ^ 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (parD_le m) 2
  have h2 : (parD m : ℝ) ^ 2 * ρ ^ 2 ≤ (m / Real.log m ^ 2) ^ 2 * (c ^ 2 / m ^ 2) :=
    mul_le_mul hD (sq_radius_le h0 h1) (sq_nonneg _) (by positivity)
  have h3 : ((m : ℝ) / Real.log m ^ 2) ^ 2 * (c ^ 2 / m ^ 2) = c ^ 2 / Real.log m ^ 4 := by
    field_simp
  have h4 : c ^ 2 / Real.log m ^ 4 ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; linarith [h.slab_min]
  rw [slabMinR]
  nlinarith [sq_nonneg ρ]

/-- `𝔠ᵢ ≤ 4 D / log m`. -/
theorem Large.slabCR_le (h : Large c ε m) (hε : 0 < ε) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ c / m) :
    slabCR (parD m) (parB ε m) ρ ≤ 4 * parD m / Real.log m := by
  have hL : 0 < Real.log m := one_pos.trans_le h.one_le
  have hm := h.pos
  have hH := h.H_ge_half
  have hH0 : (0 : ℝ) < H (parD m) := by linarith
  have h2 : (parB ε m : ℝ) * parD m * ρ ^ 2 ≤
      (2 + ε) * (m / Real.log m) * (m / Real.log m ^ 2) * (c ^ 2 / m ^ 2) :=
    mul_le_mul (mul_le_mul (h.parB_le hε) (parD_le m) (Nat.cast_nonneg _) (by positivity))
      (sq_radius_le h0 h1) (sq_nonneg _) (by positivity)
  have h3 : (2 + ε) * ((m : ℝ) / Real.log m) * (m / Real.log m ^ 2) * (c ^ 2 / m ^ 2) =
      (2 + ε) * c ^ 2 / Real.log m ^ 3 := by
    field_simp
  have h4 : (2 + ε) * c ^ 2 / Real.log m ^ 3 ≤ 1 / 20 := by
    rw [div_le_iff₀ (by positivity)]; linarith [h.slab_cst]
  have hterm (j : ℕ) (hj : j ∈ Icc 1 (parD m)) : (p (parD m) j : ℝ) *
      (j + parB ε m * (20 * j ^ 2 * ρ ^ 2)) ≤ 4 / Real.log m := by
    have hj1 := Finset.mem_Icc.mp hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1.1
    have hjD : (j : ℝ) ≤ parD m := by exact_mod_cast hj1.2
    have e : (p (parD m) j : ℝ) * (j + parB ε m * (20 * j ^ 2 * ρ ^ 2)) =
        (1 + 20 * (parB ε m * j * ρ ^ 2)) / H (parD m) := by
      rw [p]; push_cast; field_simp
    have h5 : (parB ε m : ℝ) * j * ρ ^ 2 ≤ parB ε m * parD m * ρ ^ 2 := by gcongr
    rw [e, div_le_div_iff₀ hH0 hL]
    nlinarith
  rw [slabCR]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- Condition (5.6) for the parameters of Section 5.2. -/
theorem Large.criterion (h : Large c ε m) (hε : 0 < ε) {r : Fin m → ℝ}
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ c / m) :
    ∑ i, slabCR (parD m) (parB ε m) (r i) ^ 2 / (parD m * slabMinR (parD m) (r i)) <
      Omega (parD m) * (Gam m (parD m) (parB ε m) : ℝ) ^ 2 := by
  have hL : 0 < Real.log m := one_pos.trans_le h.one_le
  have hm := h.pos
  have hD : (0 : ℝ) < parD m := by exact_mod_cast h.parD_pos
  have hO : (1 : ℝ) ≤ Omega (parD m) := by exact_mod_cast one_le_Omega _
  have hterm (i : Fin m) : slabCR (parD m) (parB ε m) (r i) ^ 2 /
      (parD m * slabMinR (parD m) (r i)) ≤ 32 * m / Real.log m ^ 4 := by
    have h1 := h.slabMinR_ge (hr i).1 (hr i).2
    have h2 : slabCR (parD m) (parB ε m) (r i) ^ 2 ≤ (4 * parD m / Real.log m) ^ 2 :=
      pow_le_pow_left₀ (slabCR_nonneg _ _ _) (h.slabCR_le hε (hr i).1 (hr i).2) 2
    calc slabCR (parD m) (parB ε m) (r i) ^ 2 / (parD m * slabMinR (parD m) (r i))
        ≤ (4 * parD m / Real.log m) ^ 2 / (parD m * (1 / 2)) :=
          div_le_div₀ (sq_nonneg _) h2 (by positivity) (mul_le_mul_of_nonneg_left h1 hD.le)
      _ = 32 / Real.log m ^ 2 * parD m := by field_simp; ring
      _ ≤ 32 / Real.log m ^ 2 * (m / Real.log m ^ 2) :=
          mul_le_mul_of_nonneg_left (parD_le m) (by positivity)
      _ = 32 * m / Real.log m ^ 4 := by field_simp
  have hG := h.Gam_ge hε
  have hG2 : (ε / 8 * (m / Real.log m)) ^ 2 ≤ (Gam m (parD m) (parB ε m) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hG 2
  calc ∑ i, slabCR (parD m) (parB ε m) (r i) ^ 2 / (parD m * slabMinR (parD m) (r i))
      ≤ m * (32 * m / Real.log m ^ 4) := by
        refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hterm i).trans (le_of_eq ?_)
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ < (ε / 8 * (m / Real.log m)) ^ 2 := by
        have e₁ : (m : ℝ) * (32 * m / Real.log m ^ 4) =
            2048 * (m ^ 2 / (64 * Real.log m ^ 4)) := by field_simp; ring
        have e₂ : (ε / 8 * (m / Real.log m)) ^ 2 =
            ε ^ 2 * Real.log m ^ 2 * (m ^ 2 / (64 * Real.log m ^ 4)) := by field_simp; ring
        rw [e₁, e₂]
        exact mul_lt_mul_of_pos_right h.gap (by positivity)
    _ ≤ (Gam m (parD m) (parB ε m) : ℝ) ^ 2 := hG2
    _ ≤ Omega (parD m) * (Gam m (parD m) (parB ε m) : ℝ) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hO

/-- `2B + M - 3 ≤ (1 + ε) m / log m`. -/
theorem Large.cost_bound (h : Large c ε m) (hε : 0 < ε) :
    (cost (parB ε m) (parD m) : ℝ) ≤ (1 + ε) * (m / Real.log m) := by
  have hL : 0 < Real.log m := one_pos.trans_le h.one_le
  have hm := h.pos
  have hB := (Nat.ceil_lt_add_one (a := (1 + ε / 2) * (m / (2 * Real.log m)))
    (by positivity)).le
  rw [← parB] at hB
  have h0 : 0 < parB ε m := Nat.ceil_pos.mpr (by positivity)
  have hD := h.parD_pos
  have h1 : (cost (parB ε m) (parD m) : ℝ) = 2 * parB ε m + parD m - 3 := by
    rw [cost, Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : (m : ℝ) / Real.log m ^ 2 ≤ ε / 2 * (m / Real.log m) := by
    have : ε / 2 * ((m : ℝ) / Real.log m) = ε * Real.log m / 2 * (m / Real.log m ^ 2) := by
      field_simp
    rw [this]
    exact le_mul_of_one_le_left (by positivity) (by linarith [h.cost_le])
  have h3 : 2 * ((1 + ε / 2) * (m / (2 * Real.log m))) = (1 + ε / 2) * (m / Real.log m) := by
    field_simp
  rw [h1]
  linarith [parD_le m]

/-- Section 5.2 for one `m`: Proposition 5.3 applies with cost at most `(1 + ε) m / log m`. -/
theorem Large.sqm_le (h : Large c ε m) (hε : 0 < ε) {r : Fin m → ℝ}
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ c / m) : sqm m r ≤ cost (parB ε m) (parD m) := by
  have hL : 0 < Real.log m := one_pos.trans_le h.one_le
  have hm := h.pos
  have hG : (0 : ℝ) < Gam m (parD m) (parB ε m) :=
    lt_of_lt_of_le (by positivity) (h.Gam_ge hε)
  have hB : 0 < parB ε m := Nat.ceil_pos.mpr (by positivity)
  exact sqm_le_iff.mpr ⟨_, _, isSqm h.parD_pos hB h.parD_pos (by exact_mod_cast hG)
    (fun i => lt_of_lt_of_le (by norm_num) (h.slabMinR_ge (hr i).1 (hr i).2))
    (h.criterion hε hr)⟩

/-- The conditions of `Large` hold for all large `m`. -/
theorem eventually_large (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, Large c ε m := by
  have hm : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun m : ℕ => Real.log m) atTop atTop := Real.tendsto_log_atTop.comp hm
  have hge (a : ℝ) : ∀ᶠ m : ℕ in atTop, a ≤ Real.log m := hL.eventually_ge_atTop a
  have hll {a : ℝ} (ha : 0 < a) : ∀ᶠ m : ℕ in atTop,
      Real.log (Real.log m) ≤ a * Real.log m := by
    filter_upwards [hL.eventually (Real.isLittleO_log_id_atTop.bound ha), hge 0] with m h h0
    rw [id, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0] at h
    exact (le_abs_self _).trans h
  have hsq : ∀ᶠ m : ℕ in atTop, Real.log m ^ 2 ≤ m := by
    filter_upwards [hm.eventually ((Real.isLittleO_pow_log_id_atTop (n := 2)).bound one_pos)]
      with m h
    rw [id, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg m.cast_nonneg] at h
    exact h
  filter_upwards [hge 1, hsq, hll (a := ε / (4 + ε) / 2) (by positivity),
    hll (a := 1 / 4) (by norm_num), hge (8 * c ^ 2), hge (20 * (2 + ε) * c ^ 2), hge (46 / ε),
    hge (2 / ε)] with m h1 h2 h3 h4 h5 h6 h7 h8
  have h9 : 46 ≤ ε * Real.log m := by rwa [div_le_iff₀' hε] at h7
  exact
    { one_le := h1
      sq_le := h2
      loglog := by linarith
      loglog' := by linarith
      slab_min := h5.trans (le_self_pow₀ h1 (by norm_num))
      slab_cst := h6.trans (le_self_pow₀ h1 (by norm_num))
      gap := by nlinarith
      cost_le := by rwa [div_le_iff₀' hε] at h8 }

end Taper

/-! ### The theorems -/

/-- **Theorem 1.3 (i)**, with natural numbers only: for all `c` and `ε > 0` there is `m₀ > 2c` such
that for every `m ≥ m₀` and all radii `0 ≤ rᵢ ≤ c / m` there is a square-minus-majorant test of some
cost `d ≤ (1 + ε) m / log m`. -/
theorem sqm_upper_nat (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, 2 * c < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ c / m) →
      ∃ d : ℕ, sqm m r ≤ d ∧ (d : ℝ) ≤ (1 + ε) * (m / Real.log m) := by
  obtain ⟨m₁, h₁⟩ := eventually_atTop.mp (Taper.eventually_large c hε)
  obtain ⟨m₂, h₂⟩ := exists_nat_gt (2 * c)
  refine ⟨max m₁ m₂, h₂.trans_le (by exact_mod_cast le_max_right _ _), fun m hm r hr => ?_⟩
  have h := h₁ m ((le_max_left _ _).trans hm)
  exact ⟨_, h.sqm_le hε hr, h.cost_bound hε⟩

/-- **Theorem 1.3 (i)**: for all `c` and `ε > 0` there is `m₀ > 2c` such that
`d*(m, r) ≤ sqm(m, r) ≤ (1 + ε) m / log m` for every `m ≥ m₀` and all radii `0 ≤ rᵢ ≤ c / m`. The
second inequality is between extended reals. -/
theorem sqm_upper_asymptotic (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, 2 * c < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ c / m) →
      dStar m r ≤ sqm m r ∧
        ((sqm m r : ℝ≥0∞) : EReal) ≤ (((1 + ε) * (m / Real.log m) : ℝ) : EReal) := by
  obtain ⟨m₀, h₀, h⟩ := sqm_upper_nat c hε
  refine ⟨m₀, h₀, fun m hm r hr => ⟨dStar_le_sqm m r, ?_⟩⟩
  obtain ⟨d, h₁, h₂⟩ := h m hm r hr
  exact ereal_le_of_nat h₁ h₂

/-- **Theorem 1.1 (ii)**: for all `c` and `ε > 0` there is `m₀ > 2c` such that
`d*(m, r) ≤ (1 + ε) m / log m` for every `m ≥ m₀` and all radii `0 ≤ rᵢ ≤ c / m`. -/
theorem dStar_upper_asymptotic (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, 2 * c < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ c / m) →
      ((dStar m r : ℝ≥0∞) : EReal) ≤ (((1 + ε) * (m / Real.log m) : ℝ) : EReal) := by
  obtain ⟨m₀, h₀, h⟩ := sqm_upper_nat c hε
  refine ⟨m₀, h₀, fun m hm r hr => ?_⟩
  obtain ⟨d, h₁, h₂⟩ := h m hm r hr
  exact ereal_le_of_nat ((dStar_le_sqm m r).trans h₁) h₂

end Paper1
