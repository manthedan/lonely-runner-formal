module

public import Paper1FourierCertificates.Completions
public import Paper1FourierCertificates.ExtraMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Theorem 5.5: adding speeds without structure

The core speeds `v` satisfy no short relation; nothing is assumed about the additional speeds `u_a`.
If every time violates one of the required inequalities, then along the orbit
`T² ≤ ∑ᵢ Qᵢ + ∑_a Υ_a T²`, and the integral over `[0, 1]` contradicts Lemmas 5.7 and 5.11. -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus Finset Filter
open scoped ENNReal Topology

namespace Taper

variable {m : ℕ}

/-- The contradiction argument of Theorem 5.5, under explicit numerical conditions. -/
theorem Core.exists_clear {v : Fin m → ℤ} {D B M Q s₀ p m' : ℕ} {ρ θ τ δ δ₁ g : ℝ}
    (h : Core v D B ρ θ) (hB : 1 ≤ B) (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hcost : (cost B M : ℕ∞) < lambda1 v) {r : Fin m → ℝ} (hr : ∀ i, 0 < slabMinR M (r i))
    (hI : 0 < ∫ x, (T D B : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m)
    (hcore : ∑ i, slabCR D B (r i) ^ 2 / (M * slabMinR M (r i)) * ((Omega D : ℝ) ^ m / Omega D) ≤
      δ₁ * ∫ x, (T D B : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m)
    (hδ : 0 < δ)
    (hg : (1 + δ) * (1 + 2 / H D) ^ (2 * p) *
          (∫ x, (T D B : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m +
            Q * (B ^ 2 * (orbErr m D s₀ θ ρ * (Omega D : ℝ) ^ m))) +
        (1 + 1 / δ) * 4 ^ p * ((p * D) ^ 2 * (Omega D : ℝ) ^ m * (1 + Q * orbErr m D s₀ θ ρ)) ≤
      g * ∫ x, (T D B : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m)
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) (hc : 0 < 1 - 1 / (4 * Q * τ ^ 2))
    {u : Fin m' → ℤ} {r' : Fin m' → ℝ} (hr' : ∀ a, 0 ≤ r' a) {K : Fin m' → Finset (Fin m)}
    (hp : ∀ a, (K a).card ≤ p) (hK : ∀ a, NoShort v D Q s₀ (u a) (K a))
    (hsum : δ₁ + (∑ a, 2 * (r' a + τ) / (1 - 1 / (4 * Q * τ ^ 2))) * g < 1)
    (φ : Fin m → ℝ) (φ' : Fin m' → ℝ) :
    ∃ t : ℝ, (∀ i, r i < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖) ∧
      ∀ a, r' a < ‖((u a * t + φ' a : ℝ) : UnitAddCircle)‖ := by
  by_contra! hno
  set c := 1 - 1 / (4 * (Q : ℝ) * τ ^ 2) with hcdef
  set I := ∫ x, (T D B : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m
  set x : ℝ → UnitAddTorus (Fin m) := orb (fun i => v i) φ with hx
  have hxc : Continuous x := continuous_orb _ φ
  have hTc : Continuous fun t => T D B (x t) := (continuous_trigSum _ _).comp hxc
  have hQc (i : Fin m) : Continuous fun t => Taper.Q D B M r i (x t) := by
    have h1 := (continuous_of_mem (trigSpan_le _ (Q_trig (D := D) (r := r) hB hM i))).comp hxc
    simpa [Function.comp_def] using Complex.continuous_re.comp h1
  set F : Fin m' → ℝ → ℝ := fun a t => slabMaj Q (r' a + τ) c (u a * t + φ' a) with hF
  have hFc (a : Fin m') : Continuous (F a) := (continuous_slabMaj hQ _ c).comp (by fun_prop)
  have hF0 (a : Fin m') (t : ℝ) : 0 ≤ F a t :=
    slabMaj_nonneg Q (by linarith [hr' a]) hc _
  -- At every time one of the majorants dominates `T²`.
  have hpt (t : ℝ) : T D B (x t) ^ 2 ≤
      ∑ i, Taper.Q D B M r i (x t) + ∑ a, F a t * T D B (x t) ^ 2 := by
    have h1 : 0 ≤ ∑ i, Taper.Q D B M r i (x t) :=
      Finset.sum_nonneg fun i _ => Q_nonneg hr i _
    have h2 : 0 ≤ ∑ a, F a t * T D B (x t) ^ 2 :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hF0 a t) (sq_nonneg _)
    by_cases hi : ∀ i, r i < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖
    · obtain ⟨a, ha⟩ := hno t hi
      have h3 : 1 ≤ F a t := one_le_slabMaj hQ hτ hτ' hc ha
      have h4 := Finset.single_le_sum (f := fun a => F a t * T D B (x t) ^ 2)
        (fun a _ => mul_nonneg (hF0 a t) (sq_nonneg _)) (Finset.mem_univ a)
      have h5 := le_mul_of_one_le_left (sq_nonneg (T D B (x t))) h3
      linarith
    · push Not at hi
      obtain ⟨i, hi⟩ := hi
      have h3 := T_sq_le_Q h.one_le hB hM hr (x := x t) hi
      have h4 := Finset.single_le_sum (f := fun i => Taper.Q D B M r i (x t))
        (fun i _ => Q_nonneg hr i _) (Finset.mem_univ i)
      linarith
  -- Integrate over `[0, 1]`.
  have hTT : ∫ t in (0 : ℝ)..1, T D B (x t) ^ 2 = I := by
    refine IsTrigPoly.orbit_mean (lt_of_le_of_lt ?_ hcost) φ T_trig.sq
    exact_mod_cast (by rw [cost]; omega : B - 1 + (B - 1) ≤ cost B M)
  have hQQ (i : Fin m) : ∫ t in (0 : ℝ)..1, Taper.Q D B M r i (x t) ≤
      slabCR D B (r i) ^ 2 / (M * slabMinR M (r i)) * ((Omega D : ℝ) ^ m / Omega D) :=
    (IsTrigPoly.orbit_mean hcost φ (Q_trig hB hM i)).trans_le (integral_Q_le hB hM hr i)
  have hFF (a : Fin m') : ∫ t in (0 : ℝ)..1, F a t * T D B (x t) ^ 2 ≤
      2 * (r' a + τ) / c * (g * I) :=
    (h.integral_T_sq_le (hK a) hQ (hp a) (by linarith [hr' a]) hc hδ φ (φ' a)).trans
      (mul_le_mul_of_nonneg_left hg (div_nonneg (by linarith [hr' a]) hc.le))
  have hFT (a : Fin m') : Continuous fun t => F a t * T D B (x t) ^ 2 := (hFc a).mul (hTc.pow 2)
  have hc1 : Continuous fun t => ∑ i, Taper.Q D B M r i (x t) :=
    continuous_finsetSum _ fun i _ => hQc i
  have hc2 : Continuous fun t => ∑ a, F a t * T D B (x t) ^ 2 :=
    continuous_finsetSum _ fun a _ => hFT a
  have hint : I ≤ δ₁ * I + (∑ a, 2 * (r' a + τ) / c) * (g * I) := by
    calc I = ∫ t in (0 : ℝ)..1, T D B (x t) ^ 2 := hTT.symm
      _ ≤ ∫ t in (0 : ℝ)..1, (∑ i, Taper.Q D B M r i (x t) + ∑ a, F a t * T D B (x t) ^ 2) :=
          intervalIntegral.integral_mono_on zero_le_one ((hTc.pow 2).intervalIntegrable _ _)
            ((hc1.add hc2).intervalIntegrable _ _) fun t _ => hpt t
      _ = (∑ i, ∫ t in (0 : ℝ)..1, Taper.Q D B M r i (x t)) +
            ∑ a, ∫ t in (0 : ℝ)..1, F a t * T D B (x t) ^ 2 := by
          rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
            (hc2.intervalIntegrable _ _),
            intervalIntegral.integral_finsetSum fun i _ => (hQc i).intervalIntegrable _ _,
            intervalIntegral.integral_finsetSum fun a _ => (hFT a).intervalIntegrable _ _]
      _ ≤ _ := by
          rw [Finset.sum_mul]
          exact add_le_add ((Finset.sum_le_sum fun i _ => hQQ i).trans hcore)
            (Finset.sum_le_sum fun a _ => hFF a)
  have := mul_lt_mul_of_pos_right hsum hI
  linarith

/-! ### The parameters of Section 5.5 -/

/-- `D = ⌊m^{1 - ϑ}⌋` with `ϑ = e / (1 + e)`, so that `1 - ϑ = 1 / (1 + e)`. The manuscript's `ε` is
`3e`. -/
def extD (e : ℝ) (m : ℕ) : ℕ := ⌊(m : ℝ) ^ (1 / (1 + e))⌋₊

/-- `m^{ϑ/2}`. -/
def extY (e : ℝ) (m : ℕ) : ℝ := (m : ℝ) ^ (e / (1 + e) / 2)

/-- The factor `1 + o(1)` of Lemma 5.11 (ii), in terms of `x = log² m / m^{2ϑ}`,
`y = 2 (1 + e) / log m` and `z = 1 / m`. -/
def extG (e ς : ℝ) (p : ℕ) (x y z : ℝ) : ℝ :=
  (1 + ς) * (1 + y) ^ (2 * p) * (1 + 4 / e ^ 2 * z) + (1 + 1 / ς) * 4 ^ p * (8 * p ^ 2 / e ^ 2 * x)

/-- The proportion of the mass of `T²` that lies on the violating times. -/
def extTotal (c e ς : ℝ) (p : ℕ) (x y z : ℝ) : ℝ :=
  256 / e ^ 2 * x + (1 - 2 * ς + 2 * c * z) / (1 - z / 4) * extG e ς p x y z

/-- What the proof of Theorem 5.5 uses about the size of `m`. -/
structure ExtLarge (c e ς : ℝ) (p m : ℕ) : Prop where
  large : Large c (4 * e) m
  quot : 6 + 4 / e ≤ m / Real.log m
  slab : 20 * c ^ 2 ≤ Real.log m
  exp_le : 2 * Real.exp 1 * (1 + e) ≤ Real.log m
  var : 4 ≤ e * Real.log m
  sep : 256 * Real.log m ^ 2 ≤ e * extY e m ^ 2
  rel : 18 * p * Real.log m ^ 2 ≤ extY e m
  card : 2 * p + 1 < m
  total : extTotal c e ς p (Real.log m ^ 2 / extY e m ^ 4) (2 * (1 + e) / Real.log m) (1 / m) < 1

section Params

variable {c e ς : ℝ} {p : ℕ}

theorem ExtLarge.log_pos (h : ExtLarge c e ς p m) : 0 < Real.log m :=
  one_pos.trans_le h.large.one_le

theorem ExtLarge.one_le_m (h : ExtLarge c e ς p m) : (1 : ℝ) ≤ m := by
  exact_mod_cast (by have := h.card; omega : 1 ≤ m)

theorem ExtLarge.three_le_m (h : ExtLarge c e ς p m) (hp : 1 ≤ p) : (4 : ℝ) ≤ m := by
  exact_mod_cast (by have := h.card; omega : 4 ≤ m)

theorem ExtLarge.Y_pos (h : ExtLarge c e ς p m) : 0 < extY e m :=
  Real.rpow_pos_of_pos h.large.pos _

/-- `m^{1 - ϑ} = m / m^ϑ`. -/
theorem ExtLarge.rpow_eq (h : ExtLarge c e ς p m) (he : 0 < e) :
    (m : ℝ) ^ (1 / (1 + e)) = m / extY e m ^ 2 := by
  have hm := h.large.pos
  rw [eq_div_iff (pow_pos h.Y_pos 2).ne', extY, ← Real.rpow_natCast, ← Real.rpow_mul hm.le,
    ← Real.rpow_add hm]
  rw [show 1 / (1 + e) + e / (1 + e) / 2 * ((2 : ℕ) : ℝ) = 1 by push_cast; field_simp,
    Real.rpow_one]

theorem ExtLarge.D_le (h : ExtLarge c e ς p m) (he : 0 < e) :
    (extD e m : ℝ) ≤ m / extY e m ^ 2 := by
  rw [← h.rpow_eq he]; exact Nat.floor_le (by positivity)

theorem ExtLarge.D_pos (h : ExtLarge c e ς p m) (he : 0 < e) : 1 ≤ extD e m := by
  rw [extD, Nat.one_le_floor_iff]
  exact Real.one_le_rpow h.one_le_m (by positivity)

/-- `H_D ≥ (1 - ϑ) log m`. -/
theorem ExtLarge.H_ge (h : ExtLarge c e ς p m) : Real.log m / (1 + e) ≤ H (extD e m) := by
  have hm := h.large.pos
  have h1 : Real.log m / (1 + e) = Real.log ((m : ℝ) ^ (1 / (1 + e))) := by
    rw [Real.log_rpow hm]; ring
  rw [h1, H_eq_harmonic]
  refine le_trans (Real.log_le_log (Real.rpow_pos_of_pos hm _) ?_) (log_add_one_le_harmonic _)
  push_cast
  exact (Nat.lt_floor_add_one _).le

theorem ExtLarge.one_le_Y (h : ExtLarge c e ς p m) (he : 0 < e) : 1 ≤ extY e m :=
  Real.one_le_rpow h.one_le_m (by positivity)

theorem ExtLarge.Y_le (h : ExtLarge c e ς p m) (he : 0 < e) : extY e m ≤ m := by
  conv_rhs => rw [← Real.rpow_one (m : ℝ)]
  refine Real.rpow_le_rpow_of_exponent_le h.one_le_m ?_
  rw [div_div, div_le_one (by positivity)]; linarith

theorem ExtLarge.H_ge' (h : ExtLarge c e ς p m) (he : 0 < e) (he' : e ≤ 1 / 3) :
    3 / 4 * Real.log m ≤ H (extD e m) := by
  refine le_trans ?_ h.H_ge
  rw [le_div_iff₀ (by linarith)]
  nlinarith [h.log_pos]

theorem ExtLarge.exp_le_H (h : ExtLarge c e ς p m) (he : 0 < e) :
    2 * Real.exp 1 ≤ H (extD e m) := by
  refine le_trans ?_ h.H_ge
  rw [le_div_iff₀ (by linarith)]; exact h.exp_le

theorem ExtLarge.two_le_H (h : ExtLarge c e ς p m) (he : 0 < e) : 2 ≤ H (extD e m) := by
  have h1 := h.exp_le_H he
  have h2 := Real.add_one_le_exp 1
  exact_mod_cast (by linarith : (2 : ℝ) ≤ H (extD e m))

theorem B_ge (e : ℝ) (m : ℕ) : (1 + 2 * e) / 2 * (m / Real.log m) ≤ parB (4 * e) m := by
  refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
  rw [← div_div]; ring

theorem ExtLarge.B_le (h : ExtLarge c e ς p m) (he : 0 < e) :
    (parB (4 * e) m : ℝ) ≤ (1 + 2 * e) / 2 * (m / Real.log m) + 1 := by
  have hL := h.log_pos
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans (le_of_eq ?_)
  rw [← div_div]; ring

/-- `B ≤ m / log m`. -/
theorem ExtLarge.B_le' (h : ExtLarge c e ς p m) (he : 0 < e) (he' : e ≤ 1 / 3) :
    (parB (4 * e) m : ℝ) ≤ m / Real.log m := by
  have h1 := h.B_le he
  have h2 := h.quot
  have h3 : 0 < 4 / e := by positivity
  nlinarith

theorem ExtLarge.B_pos (h : ExtLarge c e ς p m) (he : 0 < e) : 1 ≤ parB (4 * e) m := by
  have hL := h.log_pos
  have hm := h.large.pos
  exact Nat.ceil_pos.mpr (by positivity)

/-- `Γ ≥ (e / 2) m / log m`. -/
theorem ExtLarge.Gam_ge (h : ExtLarge c e ς p m) (he : 0 < e) :
    e / 2 * (m / Real.log m) ≤ Gam m (extD e m) (parB (4 * e) m) := by
  have hL := h.log_pos
  have hm := h.large.pos
  have hH := h.H_ge
  have hO : (1 : ℝ) ≤ Omega (extD e m) := by exact_mod_cast one_le_Omega _
  have hL' : 0 < Real.log m / (1 + e) := by positivity
  have h1 : (m : ℝ) / (2 * H (extD e m) * Omega (extD e m)) ≤
      m / (2 * (Real.log m / (1 + e)) * 1) := by
    refine div_le_div_of_nonneg_left hm.le (by positivity) ?_
    exact mul_le_mul (by linarith) hO zero_le_one (by linarith)
  have h2 : (1 + 2 * e) / 2 * (m / Real.log m) - m / (2 * (Real.log m / (1 + e)) * 1) =
      e / 2 * (m / Real.log m) := by
    field_simp; ring
  rw [Gam]
  push_cast
  linarith [B_ge e m]

/-- The core conditions with `θ = 1 / (2D)` and `ρ = (e / 2) m / log m`. -/
theorem ExtLarge.core (h : ExtLarge c e ς p m) (he : 0 < e) {v : Fin m → ℤ}
    (hv : ∀ w : Fin m → ℤ, w ≠ 0 → ∑ i, w i * v i = 0 →
      (1 + 3 * e) * (m / Real.log m) < l1 w) :
    Core v (extD e m) (parB (4 * e) m) (e / 2 * (m / Real.log m)) (1 / (2 * extD e m)) where
  one_le := h.D_pos he
  two_le := h.two_le_H he
  sep_pos := by have := h.log_pos; have := h.large.pos; positivity
  tilt_nonneg := by positivity
  tilt_le := by
    have : (0 : ℝ) < extD e m := by exact_mod_cast h.D_pos he
    rw [one_div_mul_cancel (by positivity)]
  relation w h0 hw := by
    have h1 := hv w h0 hw
    have h2 := h.B_le he
    have h3 : 4 / e * e = 4 := by field_simp
    have h4 := mul_le_mul_of_nonneg_right h.quot he.le
    linarith

theorem ExtLarge.cost_lt (h : ExtLarge c e ς p m) (he : 0 < e) {v : Fin m → ℤ}
    (hv : ∀ w : Fin m → ℤ, w ≠ 0 → ∑ i, w i * v i = 0 →
      (1 + 3 * e) * (m / Real.log m) < l1 w) :
    (cost (parB (4 * e) m) (parD m) : ℕ∞) < lambda1 v := by
  have hL := h.log_pos
  have hm := h.large.pos
  refine lt_lambda1_iff.mpr fun w h0 hw => ?_
  have h1 := hv w h0 hw
  have h2 := h.B_le he
  have h3 := h.B_pos he
  have h4 := h.large.parD_pos
  have h5 : (cost (parB (4 * e) m) (parD m) : ℝ) = 2 * parB (4 * e) m + parD m - 3 := by
    rw [cost, Nat.cast_sub (by omega)]; push_cast; ring
  have h6 : (m : ℝ) / Real.log m ^ 2 ≤ e * (m / Real.log m) := by
    have : e * ((m : ℝ) / Real.log m) = e * Real.log m * (m / Real.log m ^ 2) := by field_simp
    rw [this]
    exact le_mul_of_one_le_left (by positivity) (by linarith [h.var])
  have h7 := parD_le m
  exact_mod_cast (by rw [h5]; linarith :
    (cost (parB (4 * e) m) (parD m) : ℝ) < l1 w)

/-- `3 e^{-θρ/2 + mθ²V} ≤ 3 m^{-16}` and `(2 / H_D)^{s₀} ≤ m^{-8}`, so the error of Lemma 5.10 is at most
`3 m^{-8}`. -/
theorem ExtLarge.orbErr_le (h : ExtLarge c e ς p m) (he : 0 < e) (he' : e ≤ 1 / 3) :
    orbErr m (extD e m) ⌈8 * Real.log m⌉₊ (1 / (2 * extD e m)) (e / 2 * (m / Real.log m)) ≤
      3 / m ^ 8 := by
  have hL := h.log_pos
  have hm := h.large.pos
  have hD : (0 : ℝ) < extD e m := by exact_mod_cast h.D_pos he
  have hY := h.Y_pos
  have hH := h.H_ge' he he'
  have hH0 : (0 : ℝ) < H (extD e m) := by linarith
  have hexp : Real.exp (-(8 * Real.log m)) = 1 / (m : ℝ) ^ 8 := by
    rw [Real.exp_neg, show 8 * Real.log m = Real.log ((m : ℝ) ^ 8) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity), one_div]
  have h1 : sepBound m (extD e m) (1 / (2 * extD e m)) (e / 2 * (m / Real.log m)) ≤
      Real.exp (-(8 * Real.log m)) ^ 2 := by
    rw [sepBound, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have e1 : -(1 / (2 * (extD e m : ℝ)) * (e / 2 * (m / Real.log m)) / 2) +
        m * ((1 / (2 * (extD e m : ℝ))) ^ 2 * (extD e m / (2 * (H (extD e m) : ℝ) ^ 2))) =
          -(m / extD e m * (e / (8 * Real.log m) - 1 / (8 * (H (extD e m) : ℝ) ^ 2))) := by
      field_simp; ring
    have h2 : 1 / (8 * (H (extD e m) : ℝ) ^ 2) ≤ e / (16 * Real.log m) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (3 / 4 * Real.log m) ^ 2 ≤ (H (extD e m) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hH 2
      have h4 := mul_le_mul_of_nonneg_left h3 he.le
      nlinarith [h.var]
    have h5 : extY e m ^ 2 ≤ m / extD e m := by
      rw [le_div_iff₀ hD, mul_comm, ← le_div_iff₀ (by positivity)]
      exact h.D_le he
    have h6 : e / (16 * Real.log m) ≤ e / (8 * Real.log m) - 1 / (8 * (H (extD e m) : ℝ) ^ 2) := by
      have : e / (8 * Real.log m) = 2 * (e / (16 * Real.log m)) := by field_simp; norm_num
      linarith
    have h7 : 16 * Real.log m ≤ extY e m ^ 2 * (e / (16 * Real.log m)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [h.sep]
    have h8 := mul_le_mul h5 h6 (by positivity) (by positivity)
    rw [e1]
    push_cast
    linarith
  have h2 : (2 / (H (extD e m) : ℝ)) ^ ⌈8 * Real.log m⌉₊ ≤ Real.exp (-(8 * Real.log m)) := by
    have h3 : 2 / (H (extD e m) : ℝ) ≤ Real.exp (-1) := by
      rw [div_le_iff₀ hH0, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos 1)]
      exact h.exp_le_H he
    refine (pow_le_pow_left₀ (by positivity) h3 _).trans ?_
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr (by linarith [Nat.le_ceil (8 * Real.log m)])
  have h3 : √(3 * sepBound m (extD e m) (1 / (2 * extD e m)) (e / 2 * (m / Real.log m))) ≤
      2 * Real.exp (-(8 * Real.log m)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.exp_pos (-(8 * Real.log m))]
  rw [orbErr]
  rw [hexp] at h2 h3
  refine (add_le_add h3 h2).trans (le_of_eq (by ring))

/-- `Q` times the error of Lemma 5.10 is at most `1 / m` for `Q = m⁵`. -/
theorem ExtLarge.Q_orbErr_le (h : ExtLarge c e ς p m) (he : 0 < e) (he' : e ≤ 1 / 3)
    (hp : 1 ≤ p) : ((m ^ 5 : ℕ) : ℝ) *
      orbErr m (extD e m) ⌈8 * Real.log m⌉₊ (1 / (2 * extD e m)) (e / 2 * (m / Real.log m)) ≤
        1 / m := by
  have hm := h.large.pos
  have h4 := h.three_le_m hp
  push_cast
  refine (mul_le_mul_of_nonneg_left (h.orbErr_le he he') (by positivity)).trans ?_
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hm]
  have : (m : ℝ) ^ 5 * 3 * m = 3 * m ^ 6 := by ring
  rw [this, one_mul, show (m : ℝ) ^ 8 = m ^ 2 * m ^ 6 by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- Lemma 5.8 for the parameters of this section: the set `K` has fewer than `p` elements, where `p`
depends on `e` only. -/
theorem ExtLarge.exists_noShort (h : ExtLarge c e ς p m) (he : 0 < e)
    (hp : 16 * (1 + e) / e ≤ p) {v : Fin m → ℤ}
    (hv : ∀ w : Fin m → ℤ, w ≠ 0 → ∑ i, w i * v i = 0 →
      (1 + 3 * e) * (m / Real.log m) < l1 w) {u : ℤ} (hu : u ≠ 0) :
    ∃ K : Finset (Fin m), K.card ≤ p ∧
      NoShort v (extD e m) (m ^ 5) ⌈8 * Real.log m⌉₊ u K := by
  have hL := h.log_pos
  have hm := h.large.pos
  have hm1 := h.one_le_m
  have hY := h.Y_pos
  have hYm := h.Y_le he
  have hs₂ : (⌊extY e m⌋₊ : ℝ) ≤ extY e m := Nat.floor_le hY.le
  have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
  have hrel (w : Fin m → ℤ) (h0 : w ≠ 0) (hw : ∑ i, w i * v i = 0) :
      p * ⌊extY e m⌋₊ * (⌈8 * Real.log m⌉₊ * (2 * extD e m)) < l1 w := by
    have h1 := hv w h0 hw
    have h2 : (⌈8 * Real.log m⌉₊ : ℝ) ≤ 9 * Real.log m :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith [h.large.one_le])
    have h3 : ((p * ⌊extY e m⌋₊ * (⌈8 * Real.log m⌉₊ * (2 * extD e m)) : ℕ) : ℝ) ≤
        p * extY e m * (9 * Real.log m * (2 * (m / extY e m ^ 2))) := by
      push_cast
      have := h.D_le he
      gcongr
    have h4 : p * extY e m * (9 * Real.log m * (2 * (m / extY e m ^ 2))) =
        18 * p * Real.log m ^ 2 * (m / (extY e m * Real.log m)) := by
      field_simp; ring
    have h5 := mul_le_mul_of_nonneg_right h.rel (by positivity : 0 ≤ m / (extY e m * Real.log m))
    have h6 : extY e m * (m / (extY e m * Real.log m)) = m / Real.log m := by field_simp
    have h7 : (0 : ℝ) < m / Real.log m := by positivity
    have h8 : ((p * ⌊extY e m⌋₊ * (⌈8 * Real.log m⌉₊ * (2 * extD e m)) : ℕ) : ℝ) < l1 w := by
      rw [h6] at h5
      rw [h4] at h3
      nlinarith
    exact_mod_cast h8
  have hcard : 2 * (p * ⌊extY e m⌋₊ * m ^ 5) + 1 < (⌊extY e m⌋₊ + 1) ^ p := by
    have h1 : (m : ℝ) ^ 8 ≤ (⌊extY e m⌋₊ + 1) ^ p := by
      refine le_trans ?_ (pow_le_pow_left₀ hY.le (Nat.lt_floor_add_one (extY e m)).le p)
      rw [extY, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hm.le, ← Real.rpow_natCast (m : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
      rw [div_le_iff₀ he] at hp
      rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      push_cast
      linarith
    have h2 : (2 * p + 1 : ℝ) < m := by exact_mod_cast h.card
    have h3 : (2 * (p * ⌊extY e m⌋₊ * (m : ℝ) ^ 5) + 1 : ℝ) ≤ (2 * p + 1) * m ^ 6 := by
      have h4 : (p : ℝ) * ⌊extY e m⌋₊ * (m : ℝ) ^ 5 ≤ p * m * m ^ 5 := by
        gcongr; exact_mod_cast hs₂.trans hYm
      have h5 : (1 : ℝ) ≤ m ^ 6 := one_le_pow₀ hm1
      nlinarith
    have h4 : (2 * p + 1 : ℝ) * m ^ 6 < m * m ^ 6 := mul_lt_mul_of_pos_right h2 (by positivity)
    have h5 : (m : ℝ) * m ^ 6 ≤ m ^ 8 := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hm1 (by norm_num)
    have h6 : (2 * (p * ⌊extY e m⌋₊ * (m : ℝ) ^ 5) + 1 : ℝ) < (⌊extY e m⌋₊ + 1) ^ p := by linarith
    exact_mod_cast h6
  obtain ⟨K, hK, hno⟩ := exists_pivots hrel hcard hu
  refine ⟨K, hK.le, fun w h1 h2 q hq hqQ h3 => ?_⟩
  by_contra hlt
  exact hno w h1 h2 (by omega) q hq hqQ h3

/-- `∫ T² ≥ Ωᵐ (e / 2)² (m / log m)²`. -/
theorem ExtLarge.mass_ge (h : ExtLarge c e ς p m) (he : 0 < e) :
    (Omega (extD e m) : ℝ) ^ m * (e / 2 * (m / Real.log m)) ^ 2 ≤
      ∫ x, (T (extD e m) (parB (4 * e) m) : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m := by
  have hL := h.log_pos
  have hm := h.large.pos
  have hG := h.Gam_ge he
  have hO : (0 : ℝ) < Omega (extD e m) := by exact_mod_cast Omega_pos _
  have hG0 : (0 : ℝ) < Gam m (extD e m) (parB (4 * e) m) := lt_of_lt_of_le (by positivity) hG
  refine le_trans ?_ (integral_T_sq (h.D_pos he) (by exact_mod_cast hG0))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hG 2) (by positivity)

/-- `𝔠ᵢ ≤ 4 D / log m`. -/
theorem ExtLarge.slabCR_le (h : ExtLarge c e ς p m) (he : 0 < e) (he' : e ≤ 1 / 3) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ c / m) :
    slabCR (extD e m) (parB (4 * e) m) t ≤ 4 * extD e m / Real.log m := by
  have hL := h.log_pos
  have hm := h.large.pos
  have hH := h.H_ge' he he'
  have hH0 : (0 : ℝ) < H (extD e m) := by linarith
  have hDm : (extD e m : ℝ) ≤ m :=
    (h.D_le he).trans (div_le_self hm.le (one_le_pow₀ (h.one_le_Y he)))
  have h2 : (parB (4 * e) m : ℝ) * extD e m * t ^ 2 ≤ m / Real.log m * m * (c ^ 2 / m ^ 2) :=
    mul_le_mul (mul_le_mul (h.B_le' he he') hDm (Nat.cast_nonneg _) (by positivity))
      (sq_radius_le h0 h1) (sq_nonneg _) (by positivity)
  have h3 : (m : ℝ) / Real.log m * m * (c ^ 2 / m ^ 2) = c ^ 2 / Real.log m := by field_simp
  have h4 : c ^ 2 / Real.log m ≤ 1 / 20 := by
    rw [div_le_iff₀ hL]; linarith [h.slab]
  have hterm (j : ℕ) (hj : j ∈ Icc 1 (extD e m)) : (Taper.p (extD e m) j : ℝ) *
      (j + parB (4 * e) m * (20 * j ^ 2 * t ^ 2)) ≤ 4 / Real.log m := by
    have hj1 := Finset.mem_Icc.mp hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1.1
    have hjD : (j : ℝ) ≤ extD e m := by exact_mod_cast hj1.2
    have e1 : (Taper.p (extD e m) j : ℝ) * (j + parB (4 * e) m * (20 * j ^ 2 * t ^ 2)) =
        (1 + 20 * (parB (4 * e) m * j * t ^ 2)) / H (extD e m) := by
      rw [Taper.p]; push_cast; field_simp
    have h5 : (parB (4 * e) m : ℝ) * j * t ^ 2 ≤ parB (4 * e) m * extD e m * t ^ 2 := by gcongr
    rw [e1, div_le_div_iff₀ hH0 hL]
    nlinarith
  rw [slabCR]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- Lemma 5.7: the sum over the core speeds. -/
theorem ExtLarge.core_sum_le (h : ExtLarge c e ς p m) (he : 0 < e) (he' : e ≤ 1 / 3)
    {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ c / m) :
    ∑ i, slabCR (extD e m) (parB (4 * e) m) (r i) ^ 2 / (parD m * slabMinR (parD m) (r i)) ≤
      64 * extD e m ^ 2 := by
  have hL := h.log_pos
  have hm := h.large.pos
  have hM1 : (1 : ℝ) ≤ parD m := by exact_mod_cast h.large.parD_pos
  have hM : (m : ℝ) / (2 * Real.log m ^ 2) ≤ parD m := by
    have h1 : (m : ℝ) / Real.log m ^ 2 < parD m + 1 := Nat.lt_floor_add_one _
    have h2 : (m : ℝ) / (2 * Real.log m ^ 2) = m / Real.log m ^ 2 / 2 := by field_simp
    linarith
  have hterm (i : Fin m) : slabCR (extD e m) (parB (4 * e) m) (r i) ^ 2 /
      (parD m * slabMinR (parD m) (r i)) ≤ 64 * extD e m ^ 2 / m := by
    have h1 := h.large.slabMinR_ge (hr i).1 (hr i).2
    have h2 : slabCR (extD e m) (parB (4 * e) m) (r i) ^ 2 ≤ (4 * extD e m / Real.log m) ^ 2 :=
      pow_le_pow_left₀ (slabCR_nonneg _ _ _) (h.slabCR_le he he' (hr i).1 (hr i).2) 2
    calc slabCR (extD e m) (parB (4 * e) m) (r i) ^ 2 / (parD m * slabMinR (parD m) (r i))
        ≤ (4 * extD e m / Real.log m) ^ 2 / (m / (2 * Real.log m ^ 2) * (1 / 2)) :=
          div_le_div₀ (sq_nonneg _) h2 (by positivity)
            (mul_le_mul hM h1 (by norm_num) (by linarith))
      _ = 64 * extD e m ^ 2 / m := by field_simp; ring
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hterm i).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `D² ≤ (4 / e²) x ((e / 2) m / log m)²` with `x = log² m / m^{2ϑ}`. -/
theorem ExtLarge.D_sq_le (h : ExtLarge c e ς p m) (he : 0 < e) :
    (extD e m : ℝ) ^ 2 ≤ 4 / e ^ 2 * (Real.log m ^ 2 / extY e m ^ 4) *
      (e / 2 * (m / Real.log m)) ^ 2 := by
  have hL := h.log_pos
  have hY := h.Y_pos
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (h.D_le he) 2).trans (le_of_eq ?_)
  field_simp
  norm_num

/-- Theorem 5.5 for one `m`. -/
theorem ExtLarge.exists_clear (h : ExtLarge c e ς p m) (he : 0 < e) (he' : e ≤ 1 / 3)
    (hς : 0 < ς) (hp : 16 * (1 + e) / e ≤ p) {v : Fin m → ℤ}
    (hv : ∀ w : Fin m → ℤ, w ≠ 0 → ∑ i, w i * v i = 0 →
      (1 + 3 * e) * (m / Real.log m) < l1 w)
    {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ c / m) {m' : ℕ} (hm' : (m' : ℝ) ≤ c * m)
    {u : Fin m' → ℤ} (hu : ∀ a, u a ≠ 0) {r' : Fin m' → ℝ} (hr' : ∀ a, 0 ≤ r' a)
    (hsum : ∑ a, r' a ≤ 1 / 2 - ς) (φ : Fin m → ℝ) (φ' : Fin m' → ℝ) :
    ∃ t : ℝ, (∀ i, r i < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖) ∧
      ∀ a, r' a < ‖((u a * t + φ' a : ℝ) : UnitAddCircle)‖ := by
  have hL := h.log_pos
  have hm := h.large.pos
  have hm1 := h.one_le_m
  have hY := h.Y_pos
  have hp1 : 1 ≤ p := by
    have : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp
    exact_mod_cast this
  have hm4 := h.three_le_m hp1
  have hc0 : 0 ≤ c := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hm
    linarith [m'.cast_nonneg (α := ℝ)]
  have hO1 : (1 : ℝ) ≤ Omega (extD e m) := by exact_mod_cast one_le_Omega _
  have hO : (0 : ℝ) < Omega (extD e m) := by linarith
  have hH : (0 : ℝ) < H (extD e m) := by exact_mod_cast H_pos (h.D_pos he)
  choose K hK hKs using fun a => h.exists_noShort he hp hv (hu a)
  set x := Real.log m ^ 2 / extY e m ^ 4 with hx
  set y := 2 * (1 + e) / Real.log m with hy
  set z := 1 / (m : ℝ) with hz
  set I := ∫ x, (T (extD e m) (parB (4 * e) m) : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m with hI
  set q := e / 2 * (m / Real.log m) with hq
  set P := (Omega (extD e m) : ℝ) ^ m with hP
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hz0 : 0 < z := by positivity
  have hz4 : z ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hm4
  have hq0 : 0 < q := by positivity
  have hP0 : 0 < P := by positivity
  have hmass : P * q ^ 2 ≤ I := h.mass_ge he
  have hI0 : 0 < I := lt_of_lt_of_le (by positivity) hmass
  have hDq : (extD e m : ℝ) ^ 2 ≤ 4 / e ^ 2 * x * q ^ 2 := h.D_sq_le he
  have hDI : P * (extD e m : ℝ) ^ 2 ≤ 4 / e ^ 2 * x * I := by
    have h1 := mul_le_mul_of_nonneg_left hDq hP0.le
    have h2 := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 4 / e ^ 2 * x)
    linarith
  have hBI : P * (parB (4 * e) m : ℝ) ^ 2 ≤ 4 / e ^ 2 * I := by
    have h1 : (parB (4 * e) m : ℝ) ≤ 2 / e * q := by
      refine (h.B_le' he he').trans (le_of_eq ?_)
      rw [hq]; field_simp
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2) hP0.le
    have h3 := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 4 / e ^ 2)
    have h4 : P * (2 / e * q) ^ 2 = 4 / e ^ 2 * (P * q ^ 2) := by ring
    linarith
  set κ := orbErr m (extD e m) ⌈8 * Real.log m⌉₊ (1 / (2 * extD e m)) q with hκ
  have hκ0 : 0 ≤ κ := orbErr_nonneg (h.D_pos he) _ _ _ _
  have hQκ : ((m ^ 5 : ℕ) : ℝ) * κ ≤ z := h.Q_orbErr_le he he' hp1
  have hQκ0 : 0 ≤ ((m ^ 5 : ℕ) : ℝ) * κ := by positivity
  have hcτ : 1 - 1 / (4 * ((m ^ 5 : ℕ) : ℝ) * (1 / (m : ℝ) ^ 2) ^ 2) = 1 - z / 4 := by
    rw [hz]; push_cast; field_simp
  have hcτ0 : 0 < 1 - z / 4 := by linarith
  have hy2 : 2 / (H (extD e m) : ℝ) ≤ y := by
    rw [hy, div_le_div_iff₀ hH hL]
    have := h.H_ge
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have hslab := h.core_sum_le he he' hr
  refine Core.exists_clear (h.core he hv) (h.B_pos he) h.large.parD_pos
    (Nat.one_le_pow _ _ (by exact_mod_cast hm)) (h.cost_lt he hv)
    (fun i => lt_of_lt_of_le (by norm_num) (h.large.slabMinR_ge (hr i).1 (hr i).2)) hI0
    (δ₁ := 256 / e ^ 2 * x) ?_ (δ := ς) hς (g := extG e ς p x y z) (p := p) ?_
    (τ := 1 / (m : ℝ) ^ 2) (by positivity) ?_ (by rw [hcτ]; exact hcτ0) hr' hK hKs ?_ φ φ'
  · -- the core speeds
    rw [← Finset.sum_mul]
    have h1 : P / Omega (extD e m) ≤ P := div_le_self hP0.le hO1
    have h2 := mul_le_mul hslab h1 (by positivity) (by positivity)
    have h3 : 256 / e ^ 2 * x * I = 64 * (4 / e ^ 2 * x * I) := by ring
    rw [h3]
    linarith
  · -- the factor `1 + o(1)`
    have h1 : I + ((m ^ 5 : ℕ) : ℝ) * ((parB (4 * e) m : ℝ) ^ 2 * (κ * P)) ≤
        (1 + 4 / e ^ 2 * z) * I := by
      have h2 := mul_le_mul hQκ hBI (by positivity) hz0.le
      have h3 : ((m ^ 5 : ℕ) : ℝ) * ((parB (4 * e) m : ℝ) ^ 2 * (κ * P)) =
          ((m ^ 5 : ℕ) : ℝ) * κ * (P * (parB (4 * e) m : ℝ) ^ 2) := by ring
      rw [h3]
      linarith
    have h2 : ((p : ℝ) * extD e m) ^ 2 * P * (1 + ((m ^ 5 : ℕ) : ℝ) * κ) ≤
        8 * p ^ 2 / e ^ 2 * x * I := by
      have h3 : 1 + ((m ^ 5 : ℕ) : ℝ) * κ ≤ 2 := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ((p : ℝ) * extD e m) ^ 2 * P)
      have h5 := mul_le_mul_of_nonneg_left hDI (by positivity : 0 ≤ 2 * (p : ℝ) ^ 2)
      have h6 : 2 * (p : ℝ) ^ 2 * (4 / e ^ 2 * x * I) = 8 * p ^ 2 / e ^ 2 * x * I := by ring
      linarith
    have h3 : (1 + ς) * (1 + 2 / (H (extD e m) : ℝ)) ^ (2 * p) ≤ (1 + ς) * (1 + y) ^ (2 * p) := by
      gcongr
    have h4 := mul_le_mul h3 h1 (by positivity) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 + 1 / ς) * 4 ^ p)
    refine (add_le_add h4 h5).trans (le_of_eq ?_)
    rw [extG]; ring
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · -- the total
    rw [hcτ]
    have hG0 : 0 ≤ extG e ς p x y z := by rw [extG]; positivity
    have h1 : ∑ a, 2 * (r' a + 1 / (m : ℝ) ^ 2) / (1 - z / 4) ≤
        (1 - 2 * ς + 2 * c * z) / (1 - z / 4) := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hcτ0.le
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have h2 : (m' : ℝ) * (1 / (m : ℝ) ^ 2) ≤ c * z := by
        refine (mul_le_mul_of_nonneg_right hm' (by positivity)).trans (le_of_eq ?_)
        rw [hz]; field_simp
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hG0
    have h3 : 256 / e ^ 2 * x + (1 - 2 * ς + 2 * c * z) / (1 - z / 4) * extG e ς p x y z < 1 :=
      h.total
    linarith

/-- The conditions of `ExtLarge` hold for all large `m`. -/
theorem eventually_extLarge (c : ℝ) (he : 0 < e) (hς : 0 < ς) (hς' : ς < 1 / 2) (p : ℕ) :
    ∀ᶠ m : ℕ in atTop, ExtLarge c e ς p m := by
  have hm : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun m : ℕ => Real.log m) atTop atTop := Real.tendsto_log_atTop.comp hm
  have hge (a : ℝ) : ∀ᶠ m : ℕ in atTop, a ≤ Real.log m := hL.eventually_ge_atTop a
  -- `log² m / m^{ϑ/2} → 0`
  have hLY : Tendsto (fun m : ℕ => Real.log m ^ 2 / extY e m) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := e / (1 + e) / 2) 2
      (by positivity)).tendsto_div_nhds_zero.comp hm
    refine h.congr fun m => ?_
    simp only [Function.comp_apply, extY, Real.rpow_two]
  have hY1 : ∀ᶠ m : ℕ in atTop, 1 ≤ extY e m := by
    filter_upwards [eventually_ge_atTop 1] with m h
    exact Real.one_le_rpow (by exact_mod_cast h) (by positivity)
  have hx : Tendsto (fun m : ℕ => Real.log m ^ 2 / extY e m ^ 4) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun m => ?_) ?_ hLY
    · have : 0 ≤ extY e m := Real.rpow_nonneg m.cast_nonneg _
      positivity
    · filter_upwards [hY1] with m h
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (le_self_pow₀ h (by norm_num))
  have hy : Tendsto (fun m : ℕ => 2 * (1 + e) / Real.log m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have hz : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hm
  have htotal : ∀ᶠ m : ℕ in atTop, extTotal c e ς p (Real.log m ^ 2 / extY e m ^ 4)
      (2 * (1 + e) / Real.log m) (1 / m) < 1 := by
    have hcont : ContinuousAt (fun q : ℝ × ℝ × ℝ => extTotal c e ς p q.1 q.2.1 q.2.2) (0, 0, 0) := by
      unfold extTotal extG
      fun_prop (disch := norm_num)
    have h := hcont.tendsto.comp (hx.prodMk_nhds (hy.prodMk_nhds hz))
    refine h.eventually_lt_const ?_
    simp only [extTotal, extG]
    norm_num
    nlinarith
  filter_upwards [eventually_large c (by positivity : 0 < 4 * e), hge (6 + 4 / e),
    hge (20 * c ^ 2), hge (2 * Real.exp 1 * (1 + e)), hge (4 / e), hY1,
    hLY.eventually_le_const (by positivity : (0 : ℝ) < e / 256),
    hLY.eventually_le_const (by positivity : (0 : ℝ) < 1 / (18 * p + 1)),
    eventually_gt_atTop (2 * p + 1), htotal] with m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hL0 : 0 < Real.log m := one_pos.trans_le h1.one_le
  have hY0 : 0 < extY e m := by linarith
  refine
    { large := h1
      quot := h2.trans ?_
      slab := h3
      exp_le := h4
      var := by rwa [div_le_iff₀' he] at h5
      sep := ?_
      rel := ?_
      card := h9
      total := h10 }
  · rw [le_div_iff₀ hL0, ← _root_.sq]; exact h1.sq_le
  · rw [div_le_iff₀ hY0] at h7
    have := mul_le_mul_of_nonneg_left (le_self_pow₀ h6 two_ne_zero) he.le
    linarith
  · rw [div_le_iff₀ hY0, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h8
    nlinarith [sq_nonneg (Real.log m)]

end Params

end Taper

/-- **Theorem 5.5.** For all `c, ε > 0` and `0 < ς < 1/2` there is `m₃ > 2c` such that the following
holds for all `m ≥ m₃`. Let the integer speeds `v` satisfy `λ₁(v) > (1 + ε) m / log m`, let
`0 ≤ rᵢ ≤ c / m` and let `φ` be arbitrary. Let `(u_a, r'_a, φ'_a)` be `m' ≤ cm` further triples with
positive integer speeds `u_a` and radii `r'_a ≥ 0` with `∑ r'_a ≤ 1/2 - ς`. Then some time `t` has
`‖vᵢ t + φᵢ‖ > rᵢ` for all `i` and `‖u_a t + φ'_a‖ > r'_a` for all `a`.

The hypothesis on `λ₁(v)` is an inequality of extended reals. Positivity of the `vᵢ` is not needed. -/
theorem exists_clear_extension (c : ℝ) {ε ς : ℝ} (hε : 0 < ε) (hς : 0 < ς) (hς' : ς < 1 / 2) :
    ∃ m₃ : ℕ, 2 * c < m₃ ∧ ∀ m : ℕ, m₃ ≤ m → ∀ v : Fin m → ℤ,
      (((1 + ε) * (m / Real.log m) : ℝ) : EReal) < ((lambda1 v : ℝ≥0∞) : EReal) →
      ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ c / m) → ∀ φ : Fin m → ℝ,
      ∀ m' : ℕ, (m' : ℝ) ≤ c * m → ∀ u : Fin m' → ℤ, (∀ a, 0 < u a) →
      ∀ r' : Fin m' → ℝ, (∀ a, 0 ≤ r' a) → ∑ a, r' a ≤ 1 / 2 - ς → ∀ φ' : Fin m' → ℝ,
      ∃ t : ℝ, (∀ i, r i < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖) ∧
        ∀ a, r' a < ‖((u a * t + φ' a : ℝ) : UnitAddCircle)‖ := by
  -- Decreasing `ε` weakens the hypothesis on `v`.
  set e := min ε 1 / 3 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 3 := by linarith [min_le_right ε 1]
  have he2 : 3 * e ≤ ε := by linarith [min_le_left ε 1]
  obtain ⟨p, hp⟩ := exists_nat_ge (16 * (1 + e) / e)
  obtain ⟨m₁, h₁⟩ := eventually_atTop.mp (Taper.eventually_extLarge c he0 hς hς' p)
  obtain ⟨m₂, h₂⟩ := exists_nat_gt (2 * c)
  refine ⟨max m₁ m₂, h₂.trans_le (by exact_mod_cast le_max_right _ _),
    fun m hm v hv r hr φ m' hm' u hu r' hr' hsum φ' => ?_⟩
  have h := h₁ m ((le_max_left _ _).trans hm)
  have hL := h.log_pos
  refine h.exists_clear he0 he1 hς hp (fun w h0 hw => ?_) hr hm' (fun a => (hu a).ne') hr' hsum
    φ φ'
  refine lt_of_le_of_lt ?_ (lt_lambda1_real_iff.mp hv w h0 hw)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Paper1
