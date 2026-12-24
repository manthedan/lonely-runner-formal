module

public import Paper1FourierCertificates.Defs
import Mathlib.MeasureTheory.Integral.Pi

/-! # Linear functionals of the Fourier coefficients of a trigonometric polynomial -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus

variable {m : ℕ}

/-- All trigonometric polynomials on `𝕋ᵐ`. -/
def Trig (m : ℕ) : Submodule ℂ (UnitAddTorus (Fin m) → ℂ) :=
  Submodule.span ℂ (Set.range fun n : Fin m → ℤ => ⇑(mFourier n))

theorem char_mem (n : Fin m → ℤ) : ⇑(mFourier n) ∈ Trig m :=
  Submodule.subset_span ⟨n, rfl⟩

theorem char_mem_span {d : ℕ} {n : Fin m → ℤ} (h : l1 n ≤ d) : ⇑(mFourier n) ∈ trigSpan m d :=
  Submodule.subset_span ⟨n, h, rfl⟩

theorem trigSpan_le (d : ℕ) : trigSpan m d ≤ Trig m :=
  Submodule.span_mono (Set.image_subset_range _ _)

theorem trigSpan_mono {d e : ℕ} (h : d ≤ e) : trigSpan m d ≤ trigSpan m e :=
  Submodule.span_mono (Set.image_mono fun _ hn => le_trans hn h)

theorem continuous_of_mem {F : UnitAddTorus (Fin m) → ℂ} (h : F ∈ Trig m) : Continuous F := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨n, rfl⟩ := h; exact (mFourier n).continuous
  | zero => exact continuous_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ _ h => exact h.const_smul a

theorem integrable_of_continuous {F : UnitAddTorus (Fin m) → ℂ} (h : Continuous F) :
    Integrable F (haar m) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

theorem integral_char (n : Fin m → ℤ) :
    ∫ x, mFourier n x ∂haar m = if n = 0 then 1 else 0 := by
  have h : ∫ x, mFourier n x ∂haar m = ∏ i, ∫ x, AddCircle.fourier (n i) x ∂AddCircle.haarAddCircle :=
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

theorem coeff_eq (F : UnitAddTorus (Fin m) → ℂ) (n : Fin m → ℤ) :
    mFourierCoeff F n = ∫ x, mFourier (-n) x * F x ∂haar m := rfl

theorem coeff_char (l n : Fin m → ℤ) :
    mFourierCoeff (⇑(mFourier l)) n = if n = l then 1 else 0 := by
  rw [coeff_eq]
  simp_rw [← mFourier_add]
  rw [integral_char]
  congr 1
  rw [neg_add_eq_zero]

theorem coeff_add {F G : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ Trig m) (hG : G ∈ Trig m)
    (n : Fin m → ℤ) : mFourierCoeff (F + G) n = mFourierCoeff F n + mFourierCoeff G n := by
  simp only [coeff_eq, Pi.add_apply, mul_add]
  exact integral_add
    (integrable_of_continuous ((mFourier _).continuous.mul (continuous_of_mem hF)))
    (integrable_of_continuous ((mFourier _).continuous.mul (continuous_of_mem hG)))

theorem coeff_smul (a : ℂ) (F : UnitAddTorus (Fin m) → ℂ) (n : Fin m → ℤ) :
    mFourierCoeff (a • F) n = a * mFourierCoeff F n := by
  simp only [coeff_eq, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a]
  exact integral_const_mul _ _

theorem coeff_finite {F : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ Trig m) :
    (Function.support (mFourierCoeff F)).Finite := by
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    refine (Set.finite_singleton l).subset fun n hn => ?_
    by_contra h
    exact hn (by rw [coeff_char]; exact ite_eq_right h)
  | zero => simp [Function.support, coeff_eq]
  | add _ _ hF hG h₁ h₂ =>
    refine (h₁.union h₂).subset fun n hn => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hn (by rw [coeff_add hF hG, h.1, h.2, add_zero])
  | smul a _ _ h =>
    refine h.subset fun n hn h0 => hn ?_
    rw [coeff_smul, h0, mul_zero]

/-- The functional `F ↦ ∑ₙ F̂(n) g(n)`. -/
def wsum (g : (Fin m → ℤ) → ℂ) (F : UnitAddTorus (Fin m) → ℂ) : ℂ :=
  ∑ᶠ n, mFourierCoeff F n * g n

variable (g : (Fin m → ℤ) → ℂ)

theorem wsum_finite {F : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ Trig m) :
    (Function.support fun n => mFourierCoeff F n * g n).Finite :=
  (coeff_finite hF).subset fun _ hn h => hn (by simp only [h, zero_mul])

theorem wsum_char (l : Fin m → ℤ) : wsum g ⇑(mFourier l) = g l := by
  rw [wsum, finsum_eq_single _ l]
  · simp [coeff_char]
  · intro n hn; simp [coeff_char, hn]

theorem wsum_add {F G : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ Trig m) (hG : G ∈ Trig m) :
    wsum g (F + G) = wsum g F + wsum g G := by
  simp only [wsum, coeff_add hF hG, add_mul]
  exact finsum_add_distrib (wsum_finite g hF) (wsum_finite g hG)

theorem wsum_smul (a : ℂ) (F : UnitAddTorus (Fin m) → ℂ) :
    wsum g (a • F) = a * wsum g F := by
  simp only [wsum, coeff_smul, mul_assoc]
  exact (smul_finsum a _).symm

theorem wsum_zero : wsum g (0 : UnitAddTorus (Fin m) → ℂ) = 0 := by
  simpa using wsum_smul g 0 0

theorem wsum_sum {ι : Type*} (s : Finset ι) (F : ι → UnitAddTorus (Fin m) → ℂ)
    (h : ∀ i ∈ s, F i ∈ Trig m) : wsum g (∑ i ∈ s, F i) = ∑ i ∈ s, wsum g (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wsum_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, wsum_add g (h a (by simp))
      (Submodule.sum_mem _ fun i hi => h i (by simp [hi])), ih fun i hi => h i (by simp [hi])]

/-- The mean is the coefficient at zero. -/
theorem integral_eq_wsum {F : UnitAddTorus (Fin m) → ℂ} :
    ∫ x, F x ∂haar m = wsum (fun n => if n = 0 then 1 else 0) F := by
  rw [wsum, finsum_eq_single _ 0 fun n hn => by simp [hn]]
  simp [coeff_eq, mFourier_zero]

theorem Lam_eq {k : ℕ} (f : UnitAddTorus (Fin k) → ℝ) :
    Lam f = wsum (fun n => (gamma (k + 1) (suppCard n) : ℂ)) fun x => (f x : ℂ) := rfl

theorem supportSum_eq {k : ℕ} (s : ℕ) (f : UnitAddTorus (Fin k) → ℝ) :
    supportSum s f = wsum (fun n => if suppCard n = s then 1 else 0) fun x => (f x : ℂ) := rfl

/-- Products of trigonometric polynomials: degrees add. -/
theorem mul_mem {d e : ℕ} {F G : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ trigSpan m d)
    (hG : G ∈ trigSpan m e) : F * G ∈ trigSpan m (d + e) := by
  have h := Submodule.mul_mem_mul hF hG
  rw [trigSpan, trigSpan, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  refine ⟨n + l, ?_, by ext x; exact mFourier_add⟩
  calc l1 (n + l) ≤ ∑ i, ((n i).natAbs + (l i).natAbs) :=
        Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _
    _ = l1 n + l1 l := Finset.sum_add_distrib
    _ ≤ d + e := add_le_add hn hl

/-- `d*(m, r) ≤ d` means exactly that a test of degree at most `d` exists. -/
theorem dStar_le_iff {r : Fin m → ℝ} {d : ℕ} :
    dStar m r ≤ d ↔ ∃ P : UnitAddTorus (Fin m) → ℝ, IsTrigPoly d P ∧ IsTest r P := by
  refine ⟨fun h => ?_, fun h => iInf₂_le d h⟩
  by_contra hno
  have : ((d + 1 : ℕ) : ℕ∞) ≤ dStar m r := le_iInf₂ fun e ⟨P, hP, ht⟩ => by
    by_contra hlt
    have : e < d + 1 := by exact_mod_cast not_le.mp hlt
    exact hno ⟨P, trigSpan_mono (by omega) hP, ht⟩
  have : d + 1 ≤ d := by exact_mod_cast this.trans h
  omega

end Paper1
