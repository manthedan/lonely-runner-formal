module

public import Paper1FourierCertificates.Functional
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Prod

/-! # `d*(m, 0) ≤ d*(m + 1, 0)`

Integrate a test over its last coordinate. -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus

variable {m : ℕ}

/-- Append a last coordinate. -/
def app (y : UnitAddTorus (Fin m)) (t : UnitAddCircle) : UnitAddTorus (Fin (m + 1)) :=
  Fin.snoc (α := fun _ => UnitAddCircle) y t

theorem char_app (n : Fin (m + 1) → ℤ) (y : UnitAddTorus (Fin m)) (t : UnitAddCircle) :
    mFourier n (app y t) =
      mFourier (fun j => n j.castSucc) y * AddCircle.fourier (n (Fin.last m)) t := by
  change ∏ j, AddCircle.fourier (n j) (app y t j) = (∏ j : Fin m, _) * _
  rw [Fin.prod_univ_castSucc]
  simp [app]

theorem integral_char_app (n : Fin (m + 1) → ℤ) (y : UnitAddTorus (Fin m)) :
    ∫ t, mFourier n (app y t) ∂AddCircle.haarAddCircle =
      if n (Fin.last m) = 0 then mFourier (fun j => n j.castSucc) y else 0 := by
  have h1 (l : ℤ) : ∫ x : UnitAddCircle, AddCircle.fourier l x ∂AddCircle.haarAddCircle
      = if l = 0 then 1 else 0 := by
    have := congrFun (AddCircle.fourierCoeff_fourier (T := 1) l) 0
    simpa [AddCircle.fourierCoeff, Pi.single_apply, eq_comm] using this
  simp only [char_app]
  rw [integral_const_mul, h1]
  split_ifs <;> simp

theorem continuous_app (y : UnitAddTorus (Fin m)) : Continuous (app y) := by
  refine continuous_pi fun j => ?_
  refine Fin.lastCases ?_ (fun l => ?_) j
  · simp only [app, Fin.snoc_last]; exact continuous_id
  · simp only [app, Fin.snoc_castSucc]; exact continuous_const

theorem integrate_last {d : ℕ} {F : UnitAddTorus (Fin (m + 1)) → ℂ}
    (hF : F ∈ trigSpan (m + 1) d) :
    (fun y => ∫ t, F (app y t) ∂AddCircle.haarAddCircle) ∈ trigSpan m d ∧
      ∫ y, ∫ t, F (app y t) ∂AddCircle.haarAddCircle ∂haar m = ∫ x, F x ∂haar (m + 1) := by
  have hi {G : UnitAddTorus (Fin (m + 1)) → ℂ} (hG : G ∈ trigSpan (m + 1) d)
      (y : UnitAddTorus (Fin m)) :
      Integrable (fun t => G (app y t)) AddCircle.haarAddCircle :=
    ((continuous_of_mem (trigSpan_le _ hG)).comp
      (continuous_app y)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, hn, rfl⟩ := h
    simp only [integral_char_app]
    have hl : l1 n = l1 (fun j : Fin m => n j.castSucc) + (n (Fin.last m)).natAbs :=
      Fin.sum_univ_castSucc fun j => (n j).natAbs
    split_ifs with h0
    · refine ⟨char_mem_span (by have : l1 n ≤ d := hn; omega), ?_⟩
      rw [integral_char, integral_char]
      congr 1
      rw [eq_iff_iff]
      constructor
      · intro h; ext j
        refine Fin.lastCases h0 (fun l => congrFun h l) j
      · rintro rfl; rfl
    · refine ⟨Submodule.zero_mem _, ?_⟩
      rw [integral_char, ite_eq_right (fun h => h0 (by rw [h]; rfl))]
      simp
  | zero =>
    simp only [Pi.zero_apply, integral_zero]
    exact ⟨Submodule.zero_mem _, trivial⟩
  | add F G hF hG h₁ h₂ =>
    have e (y : UnitAddTorus (Fin m)) : ∫ t, (F + G) (app y t) ∂AddCircle.haarAddCircle =
        ∫ t, F (app y t) ∂AddCircle.haarAddCircle + ∫ t, G (app y t) ∂AddCircle.haarAddCircle :=
      integral_add (hi hF y) (hi hG y)
    simp only [e]
    refine ⟨Submodule.add_mem _ h₁.1 h₂.1, ?_⟩
    rw [integral_add (integrable_of_continuous (continuous_of_mem (trigSpan_le _ h₁.1)))
      (integrable_of_continuous (continuous_of_mem (trigSpan_le _ h₂.1))), h₁.2, h₂.2]
    exact (integral_add (integrable_of_continuous (continuous_of_mem (trigSpan_le _ hF)))
      (integrable_of_continuous (continuous_of_mem (trigSpan_le _ hG)))).symm
  | smul a F hF h =>
    have e (y : UnitAddTorus (Fin m)) : ∫ t, (a • F) (app y t) ∂AddCircle.haarAddCircle =
        a * ∫ t, F (app y t) ∂AddCircle.haarAddCircle := integral_const_mul _ _
    simp only [e]
    refine ⟨Submodule.smul_mem _ a h.1, ?_⟩
    rw [integral_const_mul, h.2]
    exact (integral_const_mul _ _).symm

/-- Section 2.1: `d*(m, 0) ≤ d*(m + 1, 0)`. -/
theorem dStar_mono (m : ℕ) : dStar m (fun _ => 0) ≤ dStar (m + 1) (fun _ => 0) := by
  refine le_iInf₂ fun d ⟨P, hP, ht⟩ => ?_
  obtain ⟨h₁, h₂⟩ := integrate_last hP
  simp only [integral_complex_ofReal] at h₁ h₂
  refine iInf₂_le d ⟨fun y => ∫ t, P (app y t) ∂AddCircle.haarAddCircle, h₁, ⟨?_, ?_⟩⟩
  · have h : ∫ y, ∫ t, P (app y t) ∂AddCircle.haarAddCircle ∂haar m = ∫ x, P x ∂haar (m + 1) := by
      exact_mod_cast h₂
    rw [h]; exact ht.mean_pos
  · rintro y ⟨i, hi⟩
    exact integral_nonpos fun t => ht.nonpos _ ⟨i.castSucc, by simpa [app] using hi⟩

end Paper1
