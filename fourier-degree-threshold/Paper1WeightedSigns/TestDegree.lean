module

public import Paper1WeightedSigns.LowerBound
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# Elementary properties of `d*(m, r)` (Sections 1.1 and 2.1)

`dStar m r` is an infimum in `ℕ∞`. This file shows that it is the least degree of a test and that
it is finite for the radii of the manuscript.

* `lt_dStar_iff`: `d*(m, r) > d` if and only if there is no test of degree at most `d`.
* `dStar_lt_top`: a test exists if `r < 1/2`, and `exists_isTest_dStar`: then the least degree is
  attained.
* `dStar_zero_le_self`: `d*(m, 0) ≤ m`.
* `dStar_mono_radii`, `dStar_zero_le_succ`: `d*(m, 0) ≤ d*(m, r)` and `d*(m, 0) ≤ d*(m + 1, 0)`.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open MeasureTheory UnitAddTorus Finset

variable {m d : ℕ}

/-- `d*(m, r) > d` if and only if no test of degree at most `d` exists. -/
theorem lt_dStar_iff {r : Fin m → ℝ} : (d : ℕ∞) < dStar m r ↔
    ¬ ∃ P : UnitAddTorus (Fin m) → ℝ, IsTrigPoly d P ∧ IsTest r P := by
  rw [← succ_le_dStar_iff, ← ENat.natCast_add_one_le_iff]
  norm_cast

/-- The hyperplanes `xᵢ = 0` carry a probability measure if and only if their union has measure
one. -/
theorem ae_hyp_iff {μ : Measure (UnitAddTorus (Fin m))} [IsProbabilityMeasure μ] :
    (∀ᵐ x ∂μ, ∃ i, x i = 0) ↔ μ {x | ∃ i, x i = 0} = 1 := by
  have h : IsClosed {x : UnitAddTorus (Fin m) | ∃ i, x i = 0} := by
    rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  exact mem_ae_iff_prob_eq_one h.measurableSet

/-! ### Monotonicity -/

/-- Section 2.1: smaller radii allow more tests. In particular `d*(m, 0) ≤ d*(m, r)` for `r ≥ 0`. -/
theorem dStar_mono_radii {r r' : Fin m → ℝ} (h : ∀ i, r i ≤ r' i) : dStar m r ≤ dStar m r' :=
  le_iInf₂ fun d ⟨P, hP, ht⟩ => iInf₂_le d
    ⟨P, hP, ht.mean_pos, fun x ⟨i, hi⟩ => ht.nonpos x ⟨i, hi.trans (h i)⟩⟩

theorem integral_fourier (l : ℤ) :
    ∫ x : UnitAddCircle, AddCircle.fourier l x ∂AddCircle.haarAddCircle =
      if l = 0 then 1 else 0 := by
  have := congrFun (AddCircle.fourierCoeff_fourier (T := 1) l) 0
  simpa [AddCircle.fourierCoeff, Pi.single_apply, eq_comm] using this

/-- Append a last coordinate. -/
def app (y : UnitAddTorus (Fin m)) (t : UnitAddCircle) : UnitAddTorus (Fin (m + 1)) :=
  Fin.snoc (α := fun _ => UnitAddCircle) y t

theorem integral_char_app (n : Fin (m + 1) → ℤ) (y : UnitAddTorus (Fin m)) :
    ∫ t, mFourier n (app y t) ∂AddCircle.haarAddCircle =
      if n (Fin.last m) = 0 then mFourier (fun j => n j.castSucc) y else 0 := by
  have h (t : UnitAddCircle) : mFourier n (app y t) =
      mFourier (fun j => n j.castSucc) y * AddCircle.fourier (n (Fin.last m)) t := by
    change ∏ j, AddCircle.fourier (n j) (app y t j) = (∏ j : Fin m, _) * _
    rw [Fin.prod_univ_castSucc]
    simp [app]
  simp only [h]
  rw [integral_const_mul, integral_fourier]
  split_ifs <;> simp

theorem continuous_app (y : UnitAddTorus (Fin m)) : Continuous (app y) := by
  refine continuous_pi fun j => ?_
  refine Fin.lastCases ?_ (fun l => ?_) j
  · simp only [app, Fin.snoc_last]; exact continuous_id
  · simp only [app, Fin.snoc_castSucc]; exact continuous_const

/-- Integrating a trigonometric polynomial over its last variable. -/
theorem integrate_last {F : UnitAddTorus (Fin (m + 1)) → ℂ} (hF : F ∈ trigSpan (m + 1) d) :
    (fun y => ∫ t, F (app y t) ∂AddCircle.haarAddCircle) ∈ trigSpan m d ∧
      ∫ y, ∫ t, F (app y t) ∂AddCircle.haarAddCircle ∂haar m = ∫ x, F x ∂haar (m + 1) := by
  have hi {G : UnitAddTorus (Fin (m + 1)) → ℂ} (hG : G ∈ trigSpan (m + 1) d)
      (y : UnitAddTorus (Fin m)) :
      Integrable (fun t => G (app y t)) AddCircle.haarAddCircle :=
    ((continuous_of_mem hG).comp (continuous_app y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, hn, rfl⟩ := h
    simp only [integral_char_app]
    have hl : l1 n = l1 (fun j : Fin m => n j.castSucc) + (n (Fin.last m)).natAbs :=
      Fin.sum_univ_castSucc fun j => (n j).natAbs
    split_ifs with h0
    · refine ⟨Submodule.subset_span ⟨_, ?_, rfl⟩, ?_⟩
      · have : l1 n ≤ d := hn
        change l1 _ ≤ d
        omega
      · rw [integral_char_haar, integral_char_haar]
        congr 1
        rw [eq_iff_iff]
        constructor
        · intro h; ext j
          exact Fin.lastCases h0 (fun l => congrFun h l) j
        · rintro rfl; rfl
    · refine ⟨Submodule.zero_mem _, ?_⟩
      rw [integral_char_haar, ite_eq_right fun h => h0 (by rw [h]; rfl)]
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
    rw [integral_add (integrable_of_mem h₁.1 _) (integrable_of_mem h₂.1 _), h₁.2, h₂.2]
    exact (integral_add (integrable_of_mem hF _) (integrable_of_mem hG _)).symm
  | smul a F hF h =>
    have e (y : UnitAddTorus (Fin m)) : ∫ t, (a • F) (app y t) ∂AddCircle.haarAddCircle =
        a * ∫ t, F (app y t) ∂AddCircle.haarAddCircle := integral_const_mul _ _
    simp only [e]
    refine ⟨Submodule.smul_mem _ a h.1, ?_⟩
    rw [integral_const_mul, h.2]
    exact (integral_const_mul _ _).symm

/-- Section 2.1: `d*(m, 0) ≤ d*(m + 1, 0)`, by integrating a test over its last variable. -/
theorem dStar_zero_le_succ (m : ℕ) : dStar m 0 ≤ dStar (m + 1) 0 := by
  refine le_iInf₂ fun d ⟨P, hP, ht⟩ => ?_
  obtain ⟨h₁, h₂⟩ := integrate_last hP
  simp only [integral_complex_ofReal] at h₁ h₂
  refine iInf₂_le d ⟨fun y => ∫ t, P (app y t) ∂AddCircle.haarAddCircle, h₁, ⟨?_, ?_⟩⟩
  · have h : ∫ y, ∫ t, P (app y t) ∂AddCircle.haarAddCircle ∂haar m = ∫ x, P x ∂haar (m + 1) := by
      exact_mod_cast h₂
    rw [h]; exact ht.mean_pos
  · rintro y ⟨i, hi⟩
    exact integral_nonpos fun t => ht.nonpos _ ⟨i.castSucc, by simpa [app] using hi⟩

/-! ### Existence of tests -/

theorem mul_mem_trigSpan {e : ℕ} {F G : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ trigSpan m d)
    (hG : G ∈ trigSpan m e) : F * G ∈ trigSpan m (d + e) := by
  have h := Submodule.mul_mem_mul hF hG
  rw [trigSpan, trigSpan, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  refine ⟨n + l, ?_, ?_⟩
  · refine (sum_le_sum fun i _ => Int.natAbs_add_le (n i) (l i)).trans ?_
    rw [sum_add_distrib]
    exact Nat.add_le_add hn hl
  · funext x
    exact mFourier_add

theorem one_mem_trigSpan (m d : ℕ) : (1 : UnitAddTorus (Fin m) → ℂ) ∈ trigSpan m d :=
  Submodule.subset_span ⟨0, by simp [l1], congrArg DFunLike.coe mFourier_zero⟩

theorem pow_mem_trigSpan {F : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ trigSpan m d) (N : ℕ) :
    F ^ N ∈ trigSpan m (N * d) := by
  induction N with
  | zero => rw [pow_zero]; exact one_mem_trigSpan _ _
  | succ N ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_trigSpan ih hF

/-- `U(x) = ∏ᵢ (1 - cos 2πxᵢ) / 2`. -/
def riesz (x : UnitAddTorus (Fin m)) : ℝ := ∏ i, (1 - (AddCircle.fourier 1 (x i)).re) / 2

theorem abs_re_fourier_le (t : UnitAddCircle) : |(AddCircle.fourier 1 t : ℂ).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (by simp [AddCircle.fourier_apply])

theorem riesz_factor_nonneg (t : UnitAddCircle) :
    0 ≤ (1 - (AddCircle.fourier 1 t : ℂ).re) / 2 := by
  linarith [(abs_le.mp (abs_re_fourier_le t)).2]

theorem riesz_factor_le_one (t : UnitAddCircle) :
    (1 - (AddCircle.fourier 1 t : ℂ).re) / 2 ≤ 1 := by
  linarith [(abs_le.mp (abs_re_fourier_le t)).1]

theorem riesz_nonneg (x : UnitAddTorus (Fin m)) : 0 ≤ riesz x :=
  prod_nonneg fun i _ => riesz_factor_nonneg (x i)

theorem continuous_riesz : Continuous (riesz : UnitAddTorus (Fin m) → ℝ) := by
  unfold riesz
  fun_prop

/-- `U` has degree at most `m`. -/
theorem isTrigPoly_riesz : IsTrigPoly m (riesz : UnitAddTorus (Fin m) → ℝ) := by
  have key (S : Finset (Fin m)) : (fun x : UnitAddTorus (Fin m) =>
      ((∏ i ∈ S, (1 - (AddCircle.fourier 1 (x i)).re) / 2 : ℝ) : ℂ)) ∈ trigSpan m S.card := by
    induction S using Finset.cons_induction with
    | empty =>
      simp only [prod_empty, Complex.ofReal_one]
      exact one_mem_trigSpan m 0
    | cons i S hi ih =>
      have h1 : (fun x : UnitAddTorus (Fin m) => (((1 - (AddCircle.fourier 1 (x i)).re) / 2 : ℝ) : ℂ))
          = (1 / 2 : ℂ) • (1 : UnitAddTorus (Fin m) → ℂ) - (1 / 4 : ℂ) •
            (⇑(mFourier (Pi.single i 1)) + ⇑(mFourier (-Pi.single i 1))) := by
        funext x
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.one_apply, mFourier_neg,
          mFourier_single, smul_eq_mul, Complex.add_conj]
        push_cast; ring
      have h2 : (fun x : UnitAddTorus (Fin m) => (((1 - (AddCircle.fourier 1 (x i)).re) / 2 : ℝ) : ℂ))
          ∈ trigSpan m 1 := by
        have h3 : l1 (Pi.single i 1 : Fin m → ℤ) = 1 := by
          rw [l1, sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
          simp
        rw [h1]
        refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (one_mem_trigSpan _ _))
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨_, h3.le, rfl⟩)
            (Submodule.subset_span ⟨_, ?_, rfl⟩)))
        have h4 : l1 (-Pi.single i 1 : Fin m → ℤ) = l1 (Pi.single i 1 : Fin m → ℤ) := by
          simp only [l1, Pi.neg_apply, Int.natAbs_neg]
        exact (h4.trans h3).le
      rw [card_cons, add_comm]
      convert mul_mem_trigSpan h2 ih using 1
      funext x
      rw [prod_cons, Pi.mul_apply, Complex.ofReal_mul]
  have h := key univ
  rwa [card_univ, Fintype.card_fin] at h

theorem riesz_half : riesz (fun _ : Fin m => ((1 / 2 : ℝ) : UnitAddCircle)) = 1 := by
  have h : (AddCircle.fourier 1 ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) = -1 := by
    rw [AddCircle.fourier_coe_apply, ← Complex.exp_pi_mul_I]
    congr 1; push_cast; ring
  simp only [riesz, h]
  norm_num

/-- `d*(m, 0) ≤ m`: the polynomial `∏ᵢ (1 - cos 2πxᵢ)` is a test. -/
theorem dStar_zero_le_self (m : ℕ) : dStar m 0 ≤ m := by
  refine iInf₂_le m ⟨riesz, isTrigPoly_riesz, ?_, fun x ⟨i, hi⟩ => ?_⟩
  · exact continuous_riesz.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) riesz_nonneg (riesz_half.trans_ne one_ne_zero)
  · have h1 : x i = 0 := norm_le_zero_iff.mp hi
    exact (prod_eq_zero (mem_univ i) (by rw [h1, AddCircle.fourier_eval_zero]; simp)).le

/-- `U < 1` on the slabs `‖xᵢ‖ ≤ rᵢ` if `r < 1/2`. -/
theorem riesz_lt_one {r : Fin m → ℝ} (hr : ∀ i, r i < 1 / 2) {x : UnitAddTorus (Fin m)}
    (hx : ∃ i, ‖x i‖ ≤ r i) : riesz x < 1 := by
  obtain ⟨i, hi⟩ := hx
  have h1 : (1 - (AddCircle.fourier 1 (x i)).re) / 2 < 1 := by
    refine lt_of_le_of_ne (riesz_factor_le_one _) fun h => ?_
    have h2 : (AddCircle.fourier 1 (x i) : ℂ).re = -1 := by linarith
    have h3 : ‖(AddCircle.fourier 1 (x i) : ℂ)‖ = 1 := by simp [AddCircle.fourier_apply]
    have h4 : (AddCircle.fourier 1 (x i) : ℂ) = -1 := by
      have h5 := Complex.sq_norm (AddCircle.fourier 1 (x i) : ℂ)
      rw [h3, Complex.normSq_apply, h2] at h5
      refine Complex.ext (h2.trans (by simp)) ?_
      have : (AddCircle.fourier 1 (x i) : ℂ).im * (AddCircle.fourier 1 (x i) : ℂ).im = 0 := by
        linarith
      simpa using this
    have h6 : AddCircle.toCircle (x i) = AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle) := by
      apply Circle.ext
      have h7 : (AddCircle.fourier 1 ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) = -1 := by
        rw [AddCircle.fourier_coe_apply, ← Complex.exp_pi_mul_I]
        congr 1; push_cast; ring
      rw [← AddCircle.fourier_one, ← AddCircle.fourier_one, h4, h7]
    have h8 := AddCircle.injective_toCircle one_ne_zero h6
    rw [h8, AddCircle.norm_half_period_eq] at hi
    have := hr i
    norm_num at hi
    linarith
  refine lt_of_le_of_lt ?_ h1
  rw [riesz, ← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_right (riesz_factor_nonneg _)
    (prod_le_one₀ (fun j _ => riesz_factor_nonneg _) fun j _ => riesz_factor_le_one _)

/-- Section 1.1: tests exist for all radii `r < 1/2`, so `d*(m, r)` is finite. The test is `Uᴺ - ρᴺ`
for large `N`, where `ρ < 1` bounds `U` on the slabs. -/
theorem dStar_lt_top {r : Fin m → ℝ} (hr : ∀ i, r i < 1 / 2) : dStar m r < ⊤ := by
  let K : Set (UnitAddTorus (Fin m)) := {x | ∃ i, ‖x i‖ ≤ r i}
  have hK : IsCompact K := by
    have : K = ⋃ i, {x | ‖x i‖ ≤ r i} := by ext; simp [K]
    rw [this]
    exact (isClosed_iUnion_of_finite fun i =>
      isClosed_le (continuous_apply i).norm continuous_const).isCompact
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x ∈ K, riesz x ≤ ρ := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, one_pos, by simp [h]⟩
    · obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn h continuous_riesz.continuousOn
      exact ⟨riesz y, riesz_nonneg y, riesz_lt_one hr hy, fun x hx => hmax hx⟩
  obtain ⟨ρ', h1, h2⟩ := exists_between hρ1
  have hρ' : 0 < ρ' := hρ0.trans_lt h1
  let O : Set (UnitAddTorus (Fin m)) := {x | ρ' < riesz x}
  have hO : IsOpen O := isOpen_lt continuous_const continuous_riesz
  have hδ : 0 < (haar m).real O := by
    refine ENNReal.toReal_pos (hO.measure_pos _
      ⟨fun _ => ((1 / 2 : ℝ) : UnitAddCircle), ?_⟩).ne' (measure_ne_top _ _)
    change ρ' < riesz _
    rw [riesz_half]; exact h2
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ ((div_lt_one hρ').mpr h1)
  have hN' : ρ ^ N < (haar m).real O * ρ' ^ N := by
    rwa [div_pow, div_lt_iff₀ (by positivity)] at hN
  have hint (g : UnitAddTorus (Fin m) → ℝ) (hg : Continuous g) : Integrable g (haar m) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (iInf₂_le (N * m) ⟨fun x => riesz x ^ N - ρ ^ N, ?_, ?_, fun x hx => ?_⟩).trans_lt
    (ENat.natCast_lt_top _)
  · have h3 : (fun x : UnitAddTorus (Fin m) => ((riesz x ^ N - ρ ^ N : ℝ) : ℂ)) =
        (fun x => (riesz x : ℂ)) ^ N - ((ρ : ℂ) ^ N) • (1 : UnitAddTorus (Fin m) → ℂ) := by
      funext x
      simp
    rw [IsTrigPoly, h3]
    exact Submodule.sub_mem _ (pow_mem_trigSpan isTrigPoly_riesz N)
      (Submodule.smul_mem _ _ (one_mem_trigSpan _ _))
  · have hpow := hint (fun x => riesz x ^ N) (continuous_riesz.pow N)
    rw [integral_sub hpow (integrable_const _)]
    have h4 : (haar m).real O * ρ' ^ N ≤ ∫ x, riesz x ^ N ∂haar m := by
      calc (haar m).real O * ρ' ^ N = ∫ _ in O, ρ' ^ N ∂haar m := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x in O, riesz x ^ N ∂haar m :=
            setIntegral_mono_on (integrable_const _).integrableOn
              hpow.integrableOn hO.measurableSet
              fun x hx => pow_le_pow_left₀ hρ'.le (le_of_lt hx) N
        _ ≤ _ := setIntegral_le_integral hpow
            (Filter.Eventually.of_forall fun x => pow_nonneg (riesz_nonneg x) N)
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  · exact sub_nonpos.mpr (pow_le_pow_left₀ (riesz_nonneg x) (hρ x hx) N)

/-- For `r < 1/2` the least degree is attained: `d*(m, r)` is a natural number and there is a test of
this degree. -/
theorem exists_isTest_dStar {r : Fin m → ℝ} (hr : ∀ i, r i < 1 / 2) :
    ∃ (d : ℕ) (P : UnitAddTorus (Fin m) → ℝ), dStar m r = d ∧ IsTrigPoly d P ∧ IsTest r P := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (dStar_lt_top hr).ne
  by_contra h
  have h1 : (d : ℕ∞) < dStar m r := lt_dStar_iff.mpr fun ⟨P, hP, ht⟩ => h ⟨d, P, hd.symm, hP, ht⟩
  exact h1.ne hd

end Paper1Signs
