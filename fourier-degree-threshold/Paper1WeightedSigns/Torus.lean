module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.ENat.Lattice
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Slab-avoiding tests and positive cubature: Proposition 2.2, (b) ⇒ (c)

The torus is Mathlib's `UnitAddTorus (Fin m) = (Fin m → ℝ / ℤ)` with its characters
`UnitAddTorus.mFourier n x = e(n · x)`, and the norm on `ℝ / ℤ` is the distance to the nearest
integer. The definitions repeat those of the library `Paper1FourierCertificates`, so that neither
library imports the other.

`lt_dStar_of_measure` holds for every Borel probability measure on the hyperplanes `xᵢ = 0`. The
other library has it for finitely supported measures.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open MeasureTheory UnitAddTorus

/-- The Haar probability measure on `𝕋ᵐ`. -/
abbrev haar (m : ℕ) : Measure (UnitAddTorus (Fin m)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

/-- The length `|n|₁ = ∑ |nᵢ|` of a frequency. -/
def l1 {m : ℕ} (n : Fin m → ℤ) : ℕ := ∑ i, (n i).natAbs

/-- The number `|supp n|` of nonzero entries of a frequency. -/
def suppCard {ι : Type*} [Fintype ι] (n : ι → ℤ) : ℕ :=
  (Finset.univ.filter fun i => n i ≠ 0).card

theorem suppCard_le {ι : Type*} [Fintype ι] (n : ι → ℤ) : suppCard n ≤ ∑ i, (n i).natAbs := by
  rw [suppCard, Finset.card_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · exact Int.natAbs_pos.mpr h
  · exact Nat.zero_le _

theorem suppCard_removeNth {k : ℕ} (i : Fin (k + 1)) (n : Fin (k + 1) → ℤ) :
    suppCard n = (if n i ≠ 0 then 1 else 0) + suppCard (i.removeNth n) := by
  simp only [suppCard, Finset.card_filter]
  rw [Fin.sum_univ_succAbove _ i]
  rfl

/-- Complex linear combinations of the characters `e(n · x)` with `|n|₁ ≤ d`. -/
def trigSpan (m d : ℕ) : Submodule ℂ (UnitAddTorus (Fin m) → ℂ) :=
  Submodule.span ℂ ((fun n : Fin m → ℤ => ⇑(mFourier n)) '' {n | l1 n ≤ d})

/-- `P` is a real trigonometric polynomial on `𝕋ᵐ` of total degree at most `d`. -/
def IsTrigPoly {m : ℕ} (d : ℕ) (P : UnitAddTorus (Fin m) → ℝ) : Prop :=
  (fun x => (P x : ℂ)) ∈ trigSpan m d

/-- Equation (1.1): `P` has positive mean and is nonpositive on every slab `‖xᵢ‖ ≤ rᵢ`. -/
structure IsTest {m : ℕ} (r : Fin m → ℝ) (P : UnitAddTorus (Fin m) → ℝ) : Prop where
  mean_pos : 0 < ∫ x, P x ∂haar m
  nonpos : ∀ x, (∃ i, ‖x i‖ ≤ r i) → P x ≤ 0

/-- `d*(m, r)`: the least degree of a test for the radii `r` (`⊤` if there were none). -/
def dStar (m : ℕ) (r : Fin m → ℝ) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ P : UnitAddTorus (Fin m) → ℝ, IsTrigPoly d P ∧ IsTest r P), (d : ℕ∞)

variable {m : ℕ}

theorem trigSpan_mono {d e : ℕ} (h : d ≤ e) : trigSpan m d ≤ trigSpan m e :=
  Submodule.span_mono (Set.image_mono fun _ hn => le_trans hn h)

theorem continuous_of_mem {d : ℕ} {F : UnitAddTorus (Fin m) → ℂ} (h : F ∈ trigSpan m d) :
    Continuous F := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨n, -, rfl⟩ := h; exact (mFourier n).continuous
  | zero => exact continuous_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ _ h => exact h.const_smul a

theorem integrable_of_mem {d : ℕ} {F : UnitAddTorus (Fin m) → ℂ} (h : F ∈ trigSpan m d)
    (μ : Measure (UnitAddTorus (Fin m))) [IsFiniteMeasure μ] : Integrable F μ :=
  (continuous_of_mem h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

theorem integral_char_haar (n : Fin m → ℤ) :
    ∫ x, mFourier n x ∂haar m = if n = 0 then 1 else 0 := by
  have h : ∫ x, mFourier n x ∂haar m =
      ∏ i, ∫ x, AddCircle.fourier (n i) x ∂AddCircle.haarAddCircle :=
    integral_fintype_prod_eq_prod (𝕜 := ℂ) fun i x => AddCircle.fourier (n i) x
  have h1 (l : ℤ) : ∫ x : UnitAddCircle, AddCircle.fourier l x ∂AddCircle.haarAddCircle
      = if l = 0 then 1 else 0 := by
    have := congrFun (AddCircle.fourierCoeff_fourier (T := 1) l) 0
    simpa [AddCircle.fourierCoeff, Pi.single_apply, eq_comm] using this
  rw [h]
  simp only [h1]
  split_ifs with hn
  · simp [hn]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- A probability measure whose characters of length `1, …, d` have mean zero integrates every
trigonometric polynomial of degree at most `d` like Haar measure. -/
theorem integral_eq_haar {d : ℕ} (μ : Measure (UnitAddTorus (Fin m))) [IsProbabilityMeasure μ]
    (hn : ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂μ = 0)
    {F : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ trigSpan m d) : ∫ x, F x ∂μ = ∫ x, F x ∂haar m := by
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, hl, rfl⟩ := h
    rw [integral_char_haar]
    split_ifs with h0
    · subst h0
      simp only [mFourier_zero, one_apply]
      simp
    · exact hn n h0 hl
  | zero => simp
  | add F G hF hG h₁ h₂ =>
    simp only [Pi.add_apply]
    rw [integral_add (integrable_of_mem hF μ) (integrable_of_mem hG μ),
      integral_add (integrable_of_mem hF _) (integrable_of_mem hG _), h₁, h₂]
  | smul a F hF h =>
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul, h]

/-- **Proposition 2.2, (b) ⇒ (c)**: a Borel probability measure carried by `⋃ᵢ {xᵢ = 0}` whose
characters of length `1, …, d` have mean zero rules out tests of degree at most `d`, for all
radii. -/
theorem lt_dStar_of_measure {d : ℕ} (μ : Measure (UnitAddTorus (Fin m))) [IsProbabilityMeasure μ]
    (h0 : ∀ᵐ x ∂μ, ∃ i, x i = 0)
    (hn : ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂μ = 0)
    (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) : ((d + 1 : ℕ) : ℕ∞) ≤ dStar m r := by
  refine le_iInf₂ fun e ⟨P, hP, ht⟩ => ?_
  by_contra hlt
  have hed : e ≤ d := by
    have : e < d + 1 := by exact_mod_cast not_le.mp hlt
    omega
  have h := integral_eq_haar μ hn (trigSpan_mono hed hP)
  rw [integral_complex_ofReal, integral_complex_ofReal] at h
  have h' : ∫ x, P x ∂μ = ∫ x, P x ∂haar m := by exact_mod_cast h
  have : ∫ x, P x ∂μ ≤ 0 := integral_nonpos_of_ae <| h0.mono fun x ⟨i, hi⟩ =>
    ht.nonpos x ⟨i, by simpa [hi] using hr i⟩
  exact absurd ht.mean_pos (by rw [← h']; exact not_lt.mpr this)

end Paper1Signs
