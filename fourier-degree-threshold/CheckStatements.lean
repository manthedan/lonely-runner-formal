module
import Challenge
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.BigOperators

/-! Consistency checks on the definitions and statements of `Challenge.lean`. This file does not
import the libraries. -/

namespace Audit
open FourierDegreeThreshold MeasureTheory UnitAddTorus
open scoped ENNReal

-- The norm on `ℝ/ℤ` is the distance to the nearest integer.
example (x : ℝ) : ‖(x : UnitAddCircle)‖ = |x - round x| := UnitAddCircle.norm_eq

-- `mFourier n` is the character `x ↦ exp(2πi n·x)`.
example (m : ℕ) (n : Fin m → ℤ) (x : Fin m → ℝ) :
    mFourier n (fun i => (x i : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, n i * x i) := by
  change ∏ i, AddCircle.fourier (n i) (x i : UnitAddCircle) = _
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast; ring

theorem trigSpan_mono (m : ℕ) {d e : ℕ} (h : d ≤ e) : trigSpan m d ≤ trigSpan m e :=
  Submodule.span_mono (Set.image_mono fun _ hn => le_trans hn h)

/-- An infimum of natural numbers over an upward closed set is attained. -/
theorem iInf_le_iff {p : ℕ → Prop} (hp : ∀ d e, d ≤ e → p d → p e) (d : ℕ) :
    (⨅ (e : ℕ) (_ : p e), (e : ℕ∞)) ≤ d ↔ p d := by
  refine ⟨fun h => ?_, fun h => iInf₂_le d h⟩
  by_contra hd
  have : ((d + 1 : ℕ) : ℕ∞) ≤ ⨅ (e : ℕ) (_ : p e), (e : ℕ∞) := le_iInf₂ fun e he => by
    refine Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hed => hd (hp e d hed he)))
  have := Nat.cast_le.mp (this.trans h)
  omega

-- `d*(m, r) ≤ d` says that a test of degree at most `d` exists.
theorem dStar_le_iff (m d : ℕ) (r : Fin m → ℝ) :
    dStar m r ≤ d ↔ ∃ P : UnitAddTorus (Fin m) → ℝ, IsTrigPoly d P ∧ IsTest r P :=
  iInf_le_iff (fun _ _ h ⟨P, hP, ht⟩ => ⟨P, trigSpan_mono m h hP, ht⟩) d

-- `sqm(m, r) ≤ d` says that a square-minus-majorant test of cost at most `d` exists.
theorem sqm_le_iff (m d : ℕ) (r : Fin m → ℝ) : sqm m r ≤ d ↔ ∃ A Q, IsSqm d r A Q :=
  iInf_le_iff (fun _ _ h ⟨A, Q, h₁, ⟨e, he, hA⟩, h₂, h₃⟩ =>
    ⟨A, Q, h₁, ⟨e, he.trans h, hA⟩, fun i => trigSpan_mono m h (h₂ i), h₃⟩) d

-- `|A|² - ∑ᵢ Qᵢ` is a test.
example (m d : ℕ) (r : Fin m → ℝ) (A : UnitAddTorus (Fin m) → ℂ)
    (Q : Fin m → UnitAddTorus (Fin m) → ℝ) (h : IsSqm d r A Q) :
    IsTest r fun x => ‖A x‖ ^ 2 - ∑ i, Q i x := by
  obtain ⟨_, _, _, h₀, h₁, h₂⟩ := h
  refine ⟨h₂, fun x ⟨i, hi⟩ => sub_nonpos.mpr ((h₁ i x hi).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => Q i x) (fun j _ => h₀ j x) (Finset.mem_univ i)

-- If some radius is at least `1/2`, that slab is the whole torus and `d*(m, r) = ⊤`. So the
-- lower bounds, stated for `r ≥ 0`, say nothing new outside the paper's range `0 ≤ rᵢ < 1/2`.
example (m : ℕ) (r : Fin m → ℝ) (i : Fin m) (hi : 1 / 2 ≤ r i) : dStar m r = ⊤ := by
  refine iInf₂_eq_top.mpr fun d ⟨P, _, h₀, h₁⟩ => absurd h₀ (not_lt.mpr ?_)
  refine integral_nonpos fun x => h₁ x ⟨i, le_trans ?_ hi⟩
  simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x i)

-- `λ₁(1, 2, 3) ≤ 3`, from the relation `1 + 2 - 3 = 0`.
example : lambda1 ![1, 2, 3] ≤ 3 :=
  (iInf₂_le (![1, 1, -1] : Fin 3 → ℤ) ⟨by decide, by decide⟩).trans
    (by rw [show l1 ![1, 1, -1] = 3 by decide]; rfl)

-- The hypothesis of Corollary 1.4 (i) and Theorem 5.5 says that all relations are long.
example (m : ℕ) (v : Fin m → ℤ) (y : ℝ) (h : ENNReal.ofReal y < (lambda1 v : ℝ≥0∞))
    (w : Fin m → ℤ) (h₀ : w ≠ 0) (hw : ∑ i, w i * v i = 0) : y < l1 w := by
  have h₁ : (lambda1 v : ℝ≥0∞) ≤ ((l1 w : ℕ∞) : ℝ≥0∞) :=
    ENat.toENNReal_le.mpr (iInf₂_le w ⟨h₀, hw⟩)
  have h₂ := h.trans_le h₁
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at h₂
  exact (ENNReal.ofReal_lt_ofReal_iff'.mp h₂).1

-- For `d = 1`, `m = 2` the grid law puts all its mass on `j = 1`: one zero, one coordinate `1/2`.
example : gridWeight 1 2 0 = 0 ∧ gridWeight 1 2 1 = 1 ∧ gridWeight 1 2 2 = 0 := by
  norm_num [gridWeight, Nat.choose]

-- The grid hypotheses hold for `d = 2`, `m = 6`, which gives `d*(6, r) ≥ 3`.
example (r : Fin 6 → ℝ) (hr : ∀ i, 0 ≤ r i) : 3 ≤ dStar 6 r :=
  (grid_cubature 2 6 (by norm_num) (by norm_num) (by norm_num)).2.2 r hr

-- Theorem 1.3 (iii) is the case `(D, B, M) = (9, 50, 14)` of Proposition 5.3.
example : sqm 226 (fun _ => 1 / 227) ≤ 111 := by
  have hH : harmonicSum 9 = 7129 / 2520 := by
    norm_num [harmonicSum, Finset.sum_Icc_succ_top]
  have hO : taperOmega 9 = 111423423 / 101645282 := by
    norm_num [taperOmega, hH, Finset.sum_Icc_succ_top]
  have hS : slabCost 9 50 (1 / 227) = 2520 / 7129 * (9 + 45000 / 51529) := by
    norm_num [slabCost, hH, Finset.sum_Icc_succ_top]
  refine harmonic_taper 226 9 50 14 _ (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  · rw [taperGamma, hO, hH]; norm_num
  · intro i; norm_num [slabMin]
  · rw [taperGamma, hO, hH]
    simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [slabMin]

end Audit
