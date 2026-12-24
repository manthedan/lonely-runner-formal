module

public import Paper1WeightedSigns.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous dilation (Proposition 3.3)

Coordinates are indexed by a finite type `κ`, coordinate `j` has weight `w j ≥ 1`, and
`x ↦ (x_j cos(w_j θ))_j` is the dilation `dil w θ`.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open Real MeasureTheory intervalIntegral Filter Topology
open scoped BigOperators Polynomial

variable {κ : Type*}

/-- The box `∏ⱼ [-Rⱼ, Rⱼ]`. -/
def box (R : κ → ℝ) : Set (κ → ℝ) := Set.pi Set.univ fun j => Set.Icc (-R j) (R j)

/-- The simultaneous dilation `x^{(θ)} = (x_j cos(w_j θ))_j`. -/
def dil (w : κ → ℕ) (θ : ℝ) (x : κ → ℝ) : κ → ℝ := fun j => cos (w j * θ) * x j

theorem mem_box {R : κ → ℝ} {x : κ → ℝ} : x ∈ box R ↔ ∀ j, |x j| ≤ R j := by
  simp only [box, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, abs_le]

theorem isCompact_box (R : κ → ℝ) : IsCompact (box R) := isCompact_univ_pi fun _ => isCompact_Icc

theorem dil_mem_box {R : κ → ℝ} {x : κ → ℝ} (hx : x ∈ box R) (w : κ → ℕ) (θ : ℝ) :
    dil w θ x ∈ box R := by
  rw [mem_box] at hx ⊢
  intro j
  rw [dil, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (hx j)

theorem dil_zero (w : κ → ℕ) (x : κ → ℝ) : dil w 0 x = x := by
  ext j; simp [dil]

theorem continuous_dil (w : κ → ℕ) : Continuous fun p : (κ → ℝ) × ℝ => dil w p.2 p.1 := by
  unfold dil; fun_prop

theorem continuous_dil_right (w : κ → ℕ) (θ : ℝ) : Continuous (dil w θ) := by
  unfold dil; fun_prop

variable [Fintype κ]

/-! ### Upper bound for the drop of `G` -/

/-- `θ ↦ G(x^{(θ)})` is a polynomial in `cos θ`. -/
def dilPoly (w : κ → ℕ) (G : MvPolynomial κ ℝ) (x : κ → ℝ) : ℝ[X] :=
  MvPolynomial.aeval (fun j => Polynomial.C (x j) * Polynomial.Chebyshev.T ℝ (w j)) G

omit [Fintype κ] in
theorem eval_dilPoly (w : κ → ℕ) (G : MvPolynomial κ ℝ) (x : κ → ℝ) (θ : ℝ) :
    (dilPoly w G x).eval (cos θ) = MvPolynomial.eval (dil w θ x) G := by
  have h : ((Polynomial.aeval (cos θ)).comp (MvPolynomial.aeval fun j =>
      Polynomial.C (x j) * Polynomial.Chebyshev.T ℝ (w j))) = MvPolynomial.aeval (dil w θ x) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, Polynomial.aeval_C]
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.Chebyshev.T_real_cos, dil, mul_comm]
    simp
  have h2 := DFunLike.congr_fun h G
  rw [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, MvPolynomial.aeval_eq_eval] at h2
  exact h2

theorem natDegree_dilPoly_le {w : κ → ℕ} {G : MvPolynomial κ ℝ} {D : ℕ}
    (hG : G.weightedTotalDegree w ≤ D) (x : κ → ℝ) : (dilPoly w G x).natDegree ≤ D := by
  rw [dilPoly, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have h1 := (MvPolynomial.le_weightedTotalDegree w hm).trans hG
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
  refine le_trans ?_ h1
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine Polynomial.natDegree_pow_le.trans ?_
  rw [smul_eq_mul]
  refine Nat.mul_le_mul_left _ ((Polynomial.natDegree_C_mul_le _ _).trans ?_)
  rw [Polynomial.Chebyshev.natDegree_T]
  simp

/-- (3.5): the logarithmic drop of `G` along the dilation. -/
theorem drop_dil_le {w : κ → ℕ} {G : MvPolynomial κ ℝ} {D : ℕ}
    (hG : G.weightedTotalDegree w ≤ D) {R : κ → ℝ} (hpos : ∀ x ∈ box R, 0 < MvPolynomial.eval x G)
    {x : κ → ℝ} (hx : x ∈ box R) :
    ∫ θ in (-π)..π, (log (MvPolynomial.eval x G) - log (MvPolynomial.eval (dil w θ x) G)) /
      (1 - cos θ) ≤ 2 * π * D := by
  have h := (log_drop_polynomial (dilPoly w G x) fun t ht => by
    rw [← cos_arccos ht.1 ht.2, eval_dilPoly]
    exact hpos _ (dil_mem_box hx w _)).2
  have h0 := eval_dilPoly w G x 0
  rw [cos_zero, dil_zero] at h0
  simp only [h0, eval_dilPoly] at h
  rw [inv_mul_le_iff₀ (by positivity)] at h
  refine h.trans ?_
  have : ((dilPoly w G x).natDegree : ℝ) ≤ D := by exact_mod_cast natDegree_dilPoly_le hG x
  gcongr

/-! ### Uniform control of the drop -/

omit [Fintype κ] in
theorem exists_dil_lipschitz (w : κ → ℕ) (R : κ → ℝ) (G : MvPolynomial κ ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ box R, ∀ θ,
      |MvPolynomial.eval (dil w θ x) G - MvPolynomial.eval x G| ≤ C * (1 - cos θ) := by
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨0, le_rfl, fun x _ θ => by simp⟩
  | add p q hp hq =>
    obtain ⟨C₁, h₁, H₁⟩ := hp
    obtain ⟨C₂, h₂, H₂⟩ := hq
    refine ⟨C₁ + C₂, by positivity, fun x hx θ => ?_⟩
    rw [map_add, map_add, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (H₁ x hx θ) (H₂ x hx θ))
  | mul_X p j hp =>
    obtain ⟨C, h, H⟩ := hp
    obtain ⟨K, hK⟩ := (isCompact_box R).exists_bound_of_continuousOn
      (MvPolynomial.continuous_eval p).continuousOn
    refine ⟨C * |R j| + |K| * (|R j| * (w j : ℝ) ^ 2), by positivity, fun x hx θ => ?_⟩
    have hxj : |x j| ≤ |R j| := (mem_box.mp hx j).trans (le_abs_self _)
    have h1 := H x hx θ
    have h2 : |MvPolynomial.eval x p| ≤ |K| := (hK x hx).trans (le_abs_self _)
    have h0 := one_sub_cos_nonneg θ
    have h3 : |dil w θ x j - x j| ≤ |R j| * ((w j : ℝ) ^ 2 * (1 - cos θ)) := by
      rw [dil, show cos (w j * θ) * x j - x j = -(x j * (1 - cos (w j * θ))) by ring, abs_neg,
        abs_mul, abs_of_nonneg (one_sub_cos_nonneg _)]
      exact mul_le_mul hxj (one_sub_cos_nat_mul_le _ _) (one_sub_cos_nonneg _) (abs_nonneg _)
    have h4 : |dil w θ x j| ≤ |R j| := (mem_box.mp (dil_mem_box hx w θ) j).trans (le_abs_self _)
    rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
      show MvPolynomial.eval (dil w θ x) p * dil w θ x j - MvPolynomial.eval x p * x j =
        (MvPolynomial.eval (dil w θ x) p - MvPolynomial.eval x p) * dil w θ x j +
          MvPolynomial.eval x p * (dil w θ x j - x j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ C * (1 - cos θ) * |R j| + |K| * (|R j| * ((w j : ℝ) ^ 2 * (1 - cos θ))) := by gcongr
      _ = _ := by ring

theorem abs_log_sub_log_le {a b ε : ℝ} (hε : 0 < ε) (ha : ε ≤ a) (hb : ε ≤ b) :
    |log a - log b| ≤ |b - a| / ε := by
  have key {a b : ℝ} (ha : ε ≤ a) (hb : ε ≤ b) : log a - log b ≤ |b - a| / ε := by
    have ha0 := hε.trans_le ha
    have hb0 := hε.trans_le hb
    rw [← log_div ha0.ne' hb0.ne']
    refine (log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
    rw [div_sub_one hb0.ne', abs_sub_comm]
    calc (a - b) / b ≤ |a - b| / b := by gcongr; exact le_abs_self _
      _ ≤ |a - b| / ε := by gcongr
  refine abs_le.mpr ⟨?_, key ha hb⟩
  have := key hb ha
  rw [abs_sub_comm] at this
  linarith

omit [Fintype κ] in
theorem exists_log_dil_bound {w : κ → ℕ} {R : κ → ℝ} {G : MvPolynomial κ ℝ}
    (hpos : ∀ x ∈ box R, 0 < MvPolynomial.eval x G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ box R, ∀ θ,
      |(log (MvPolynomial.eval x G) - log (MvPolynomial.eval (dil w θ x) G)) / (1 - cos θ)| ≤ C := by
  rcases (box R).eq_empty_or_nonempty with he | hne
  · exact ⟨0, le_rfl, fun x hx => by simp [he] at hx⟩
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_box R).exists_isMinOn hne
    (MvPolynomial.continuous_eval G).continuousOn
  obtain ⟨C, hC, H⟩ := exists_dil_lipschitz w R G
  have h0 := hpos x₀ hx₀
  refine ⟨C / MvPolynomial.eval x₀ G, by positivity, fun x hx θ => ?_⟩
  have h1 := one_sub_cos_nonneg θ
  rw [abs_div, abs_of_nonneg h1]
  refine div_le_of_le_mul₀ h1 (by positivity) ?_
  refine (abs_log_sub_log_le h0 (hmin hx) (hmin (dil_mem_box hx w θ))).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (H x hx θ) h0.le

/-! ### Lower bound for the expected drop -/

/-- The change of variables `x' = x^{(θ)}`: the dilation maps the box into itself and has Jacobian
`∏ⱼ |cos(w_j θ)|`. -/
theorem integral_dil_le {w : κ → ℕ} {R : κ → ℝ} {g : (κ → ℝ) → ℝ} (hg : ContinuousOn g (box R))
    (hg0 : ∀ x ∈ box R, 0 ≤ g x) {θ : ℝ} (hθ : ∀ j, cos (w j * θ) ≠ 0) :
    (∏ j, |cos (w j * θ)|) * ∫ x in box R, g (dil w θ x) ≤ ∫ x in box R, g x := by
  classical
  have hB : MeasurableSet (box R) := (isCompact_box R).measurableSet
  have hdet : Matrix.det (Matrix.diagonal fun j => cos (w j * θ)) ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hθ j
  have hvol := Real.smul_map_diagonal_volume_pi hdet
  have hL : (Matrix.mulVecLin (Matrix.diagonal fun j => cos (w j * θ)) : (κ → ℝ) → κ → ℝ) =
      dil w θ := by
    ext x j; simp [Matrix.mulVec_diagonal, dil]
  rw [hL, Matrix.det_diagonal, Finset.abs_prod] at hvol
  set p : ℝ := ∏ j, |cos (w j * θ)| with hp
  have hp0 : 0 < p := Finset.prod_pos fun j _ => abs_pos.mpr (hθ j)
  set F : (κ → ℝ) → ℝ := (box R).indicator g with hF
  have hFi : Integrable F volume := (integrable_indicator_iff hB).mpr
    (hg.integrableOn_compact (isCompact_box R))
  have hF0 (x : κ → ℝ) : 0 ≤ F x := Set.indicator_nonneg hg0 x
  have hmeas : Measurable (dil w θ) := (continuous_dil_right w θ).measurable
  have hFm : Integrable F (Measure.map (dil w θ) volume) := by
    rw [← hvol] at hFi
    exact (integrable_smul_measure (by simpa using hp0) ENNReal.ofReal_ne_top).mp hFi
  have h1 : ∫ x in box R, g x = p * ∫ x, F (dil w θ x) := by
    rw [← integral_map hmeas.aemeasurable hFm.aestronglyMeasurable, ← MeasureTheory.integral_indicator hB, ← hF]
    conv_lhs => rw [← hvol]
    rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hp0.le, smul_eq_mul]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ hp0.le
  calc ∫ x in box R, g (dil w θ x) = ∫ x in box R, F (dil w θ x) :=
        setIntegral_congr_fun hB fun x hx => by
          simp only [hF, Set.indicator_of_mem (dil_mem_box hx w θ)]
    _ ≤ ∫ x, F (dil w θ x) :=
        setIntegral_le_integral (hFm.comp_measurable hmeas) (ae_of_all _ fun x => hF0 _)

/-- The unnormalized density `G β`, `β(x) = ∏ⱼ βⱼ(xⱼ)`. -/
def density (G : MvPolynomial κ ℝ) (β : κ → ℝ → ℝ) (x : κ → ℝ) : ℝ :=
  MvPolynomial.eval x G * ∏ j, β j (x j)

theorem continuousOn_prod_box {R : κ → ℝ} {β : κ → ℝ → ℝ}
    (hβ : ∀ j, ContinuousOn (β j) (Set.Icc (-R j) (R j))) :
    ContinuousOn (fun x : κ → ℝ => ∏ j, β j (x j)) (box R) :=
  continuousOn_finsetProd _ fun j _ =>
    (hβ j).comp (continuous_apply j).continuousOn fun _ hx => abs_le.mp (mem_box.mp hx j)

theorem continuousOn_density {R : κ → ℝ} {β : κ → ℝ → ℝ}
    (hβ : ∀ j, ContinuousOn (β j) (Set.Icc (-R j) (R j))) (G : MvPolynomial κ ℝ) :
    ContinuousOn (density G β) (box R) :=
  (MvPolynomial.continuous_eval G).continuousOn.mul (continuousOn_prod_box hβ)

theorem integrableOn_box {R : κ → ℝ} {f : (κ → ℝ) → ℝ} (hf : ContinuousOn f (box R)) :
    IntegrableOn f (box R) volume := hf.integrableOn_compact (isCompact_box R)

/-- (3.6): the lower bound for the expected drop of `G` at a fixed angle, before division by
`1 - cos θ` and without normalizing the density. -/
theorem expected_drop_ge {w : κ → ℕ} {R c : κ → ℝ} {β : κ → ℝ → ℝ} {G : MvPolynomial κ ℝ}
    (hβ : ∀ j, ContinuousOn (β j) (Set.Icc (-R j) (R j)))
    (hβ0 : ∀ j x, |x| ≤ R j → 0 < β j x)
    (hlog : ∀ j x y, |x| ≤ R j → |y| ≤ 1 →
      c j * ((1 - y ^ 2) * x ^ 2) ≤ log (β j (y * x)) - log (β j x))
    (hpos : ∀ x ∈ box R, 0 < MvPolynomial.eval x G)
    {θ : ℝ} (hθ : ∀ j, cos (w j * θ) ≠ 0) :
    ∑ j, c j * (∫ x in box R, density G β x * x j ^ 2) * sin (w j * θ) ^ 2 +
        (∑ j, log |cos (w j * θ)|) * ∫ x in box R, density G β x ≤
      ∫ x in box R, density G β x *
        (log (MvPolynomial.eval x G) - log (MvPolynomial.eval (dil w θ x) G)) := by
  have hB : MeasurableSet (box R) := (isCompact_box R).measurableSet
  have hg := continuousOn_density hβ G
  have hβx (x : κ → ℝ) (hx : x ∈ box R) : 0 < ∏ j, β j (x j) :=
    Finset.prod_pos fun j _ => hβ0 j _ (mem_box.mp hx j)
  have hg0 (x : κ → ℝ) (hx : x ∈ box R) : 0 < density G β x := mul_pos (hpos x hx) (hβx x hx)
  have hmaps : Set.MapsTo (dil w θ) (box R) (box R) := fun x hx => dil_mem_box hx w θ
  have hgd : ContinuousOn (fun x => density G β (dil w θ x)) (box R) :=
    hg.comp (continuous_dil_right w θ).continuousOn hmaps
  have hGc := (MvPolynomial.continuous_eval G).continuousOn (s := box R)
  have hl1 : ContinuousOn (fun x => log (MvPolynomial.eval x G)) (box R) :=
    hGc.log fun x hx => (hpos x hx).ne'
  have hl2 : ContinuousOn (fun x => log (MvPolynomial.eval (dil w θ x) G)) (box R) :=
    hl1.comp (continuous_dil_right w θ).continuousOn hmaps
  set p : ℝ := ∏ j, |cos (w j * θ)| with hp
  have hp0 : 0 < p := Finset.prod_pos fun j _ => abs_pos.mpr (hθ j)
  have hlogp : log p = ∑ j, log |cos (w j * θ)| :=
    log_prod fun j _ => (abs_pos.mpr (hθ j)).ne'
  -- the pointwise form of Jensen's inequality
  have key (x : κ → ℝ) (hx : x ∈ box R) :
      (∑ j, c j * (density G β x * x j ^ 2) * sin (w j * θ) ^ 2 + log p * density G β x) +
        (density G β x - p * density G β (dil w θ x)) ≤ density G β x *
        (log (MvPolynomial.eval x G) - log (MvPolynomial.eval (dil w θ x) G)) := by
    have h0 := hg0 x hx
    have hd := dil_mem_box hx w θ
    have h1 := hg0 _ hd
    have h2 : ∑ j, c j * x j ^ 2 * sin (w j * θ) ^ 2 ≤
        log (∏ j, β j (dil w θ x j)) - log (∏ j, β j (x j)) := by
      rw [log_prod fun j _ => (hβ0 j _ (mem_box.mp hd j)).ne',
        log_prod fun j _ => (hβ0 j _ (mem_box.mp hx j)).ne', ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      refine le_trans (le_of_eq ?_) (hlog j (x j) (cos (w j * θ)) (mem_box.mp hx j)
        (abs_cos_le_one _))
      rw [← sin_sq]; ring
    have h3 : log (density G β (dil w θ x)) - log (density G β x) =
        log (MvPolynomial.eval (dil w θ x) G) - log (MvPolynomial.eval x G) +
          (log (∏ j, β j (dil w θ x j)) - log (∏ j, β j (x j))) := by
      rw [density, density, log_mul (hpos _ hd).ne' (hβx _ hd).ne',
        log_mul (hpos x hx).ne' (hβx x hx).ne']
      ring
    have h4 : log p + log (density G β (dil w θ x)) - log (density G β x) ≤
        p * density G β (dil w θ x) / density G β x - 1 := by
      rw [← log_mul hp0.ne' h1.ne', ← log_div (mul_pos hp0 h1).ne' h0.ne']
      exact log_le_sub_one_of_pos (div_pos (mul_pos hp0 h1) h0)
    have h5 : ∑ j, c j * x j ^ 2 * sin (w j * θ) ^ 2 + log p + 1 -
        p * density G β (dil w θ x) / density G β x ≤
        log (MvPolynomial.eval x G) - log (MvPolynomial.eval (dil w θ x) G) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 h0.le
    refine le_trans (le_of_eq ?_) h6
    have h7 : density G β x * (p * density G β (dil w θ x) / density G β x) =
        p * density G β (dil w θ x) := by field_simp
    rw [mul_sub, h7, mul_add, mul_add, Finset.mul_sum]
    have h8 : ∑ j, c j * (density G β x * x j ^ 2) * sin (w j * θ) ^ 2 =
        ∑ j, density G β x * (c j * x j ^ 2 * sin (w j * θ) ^ 2) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h8]; ring
  have i0 := integrableOn_box hg
  have i1 := integrableOn_box hgd
  have i2 (j : κ) : IntegrableOn (fun x => density G β x * x j ^ 2) (box R) volume :=
    integrableOn_box (hg.mul ((continuous_apply j).pow 2).continuousOn)
  have i3 (j : κ) : IntegrableOn (fun x => c j * (density G β x * x j ^ 2) * sin (w j * θ) ^ 2)
      (box R) volume := ((i2 j).const_mul _).mul_const _
  have i4 : IntegrableOn (fun x => ∑ j, c j * (density G β x * x j ^ 2) * sin (w j * θ) ^ 2)
      (box R) volume := integrable_finsetSum _ fun j _ => i3 j
  have i5 : IntegrableOn (fun x => ∑ j, c j * (density G β x * x j ^ 2) * sin (w j * θ) ^ 2 +
      log p * density G β x) (box R) volume := i4.add (i0.const_mul (log p))
  have i6 : IntegrableOn (fun x => density G β x - p * density G β (dil w θ x)) (box R) volume :=
    i0.sub (i1.const_mul p)
  have i7 : IntegrableOn (fun x => density G β x *
      (log (MvPolynomial.eval x G) - log (MvPolynomial.eval (dil w θ x) G))) (box R) volume :=
    integrableOn_box (hg.mul (hl1.sub hl2))
  have i8 : IntegrableOn (fun x => (∑ j, c j * (density G β x * x j ^ 2) * sin (w j * θ) ^ 2 +
      log p * density G β x) + (density G β x - p * density G β (dil w θ x))) (box R) volume :=
    i5.add i6
  have hint := setIntegral_mono_on i8 i7 hB key
  rw [MeasureTheory.integral_add i5 i6, MeasureTheory.integral_add i4 (i0.const_mul (log p)),
    MeasureTheory.integral_sub i0 (i1.const_mul p),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun j _ => i3 j] at hint
  simp only [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul] at hint
  have hcv := integral_dil_le (w := w) hg (fun x hx => (hg0 x hx).le) hθ
  rw [← hlogp]
  rw [← hp] at hcv
  linarith

/-! ### Conclusion -/

/-- Proposition 3.3 for strictly positive `G`. -/
theorem dilation_of_pos {w : κ → ℕ} (hw : ∀ j, w j ≠ 0) {R c : κ → ℝ} {β : κ → ℝ → ℝ}
    {G : MvPolynomial κ ℝ} {D : ℕ} (hG : G.weightedTotalDegree w ≤ D)
    (hβ : ∀ j, ContinuousOn (β j) (Set.Icc (-R j) (R j)))
    (hβ0 : ∀ j x, |x| ≤ R j → 0 < β j x)
    (hlog : ∀ j x y, |x| ≤ R j → |y| ≤ 1 →
      c j * ((1 - y ^ 2) * x ^ 2) ≤ log (β j (y * x)) - log (β j x))
    (hpos : ∀ x ∈ box R, 0 < MvPolynomial.eval x G) :
    ∑ j, w j * (c j * ∫ x in box R, density G β x * x j ^ 2) ≤
      (D + ∑ j, (w j : ℝ)) * ∫ x in box R, density G β x := by
  have hB : MeasurableSet (box R) := (isCompact_box R).measurableSet
  have hg := continuousOn_density hβ G
  have i0 := integrableOn_box hg
  have hg0 (x : κ → ℝ) (hx : x ∈ box R) : 0 < density G β x :=
    mul_pos (hpos x hx) (Finset.prod_pos fun j _ => hβ0 j _ (mem_box.mp hx j))
  set Z : ℝ := ∫ x in box R, density G β x with hZ
  set M : κ → ℝ := fun j => ∫ x in box R, density G β x * x j ^ 2 with hM
  set μ : Measure (κ → ℝ) := volume.restrict (box R) with hμ
  set ν : Measure ℝ := volume.restrict (Set.Ioc (-π) π) with hν
  have hπ : -π ≤ π := by linarith [pi_pos]
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ]; exact (isCompact_box R).measure_lt_top⟩
  -- the divided drop as a function of `(x, θ)`
  set q : (κ → ℝ) → ℝ → ℝ := fun x θ =>
    (log (MvPolynomial.eval x G) - log (MvPolynomial.eval (dil w θ x) G)) / (1 - cos θ) with hq
  obtain ⟨C, hC, hbd⟩ := exists_log_dil_bound (w := w) hpos
  have hqm : Measurable fun z : (κ → ℝ) × ℝ => q z.1 z.2 := by
    have h1 : Measurable fun z : (κ → ℝ) × ℝ => MvPolynomial.eval z.1 G :=
      ((MvPolynomial.continuous_eval G).comp continuous_fst).measurable
    have h2 : Measurable fun z : (κ → ℝ) × ℝ => MvPolynomial.eval (dil w z.2 z.1) G :=
      ((MvPolynomial.continuous_eval G).comp (continuous_dil w)).measurable
    simp only [hq]
    exact (h1.log.sub h2.log).div (by fun_prop)
  have hprod : Integrable (fun z : (κ → ℝ) × ℝ => density G β z.1 * q z.1 z.2) (μ.prod ν) := by
    have h1 : Integrable (fun z : (κ → ℝ) × ℝ => density G β z.1) (μ.prod ν) := by
      simpa using i0.mul_prod (integrable_const (1 : ℝ) (μ := ν))
    refine h1.mul_bdd (c := C) hqm.aestronglyMeasurable ?_
    have h2 : ∀ᵐ x ∂μ, ∀ θ, ‖q x θ‖ ≤ C := by
      rw [hμ]
      exact (ae_restrict_iff' hB).mpr (ae_of_all _ fun x hx θ => hbd x hx θ)
    exact (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
      (p := fun x => ∀ θ, ‖q x θ‖ ≤ C) h2 |>.mono fun z hz => hz z.2
  -- upper bound
  have hup : ∫ θ, ∫ x, density G β x * q x θ ∂μ ∂ν ≤ 2 * π * D * Z := by
    rw [← integral_integral_swap (f := fun x θ => density G β x * q x θ) hprod]
    have h1 : ∫ x, ∫ θ, density G β x * q x θ ∂ν ∂μ ≤ ∫ x, density G β x * (2 * π * D) ∂μ := by
      refine setIntegral_mono_on ?_ (i0.mul_const _) hB fun x hx => ?_
      · exact hprod.integral_prod_left
      · rw [MeasureTheory.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (hg0 x hx).le
        have := drop_dil_le hG hpos hx
        rwa [intervalIntegral.integral_of_le hπ] at this
    refine h1.trans_eq ?_
    rw [MeasureTheory.integral_mul_const]; ring
  -- lower bound
  have j1 (j : κ) : Integrable (fun θ : ℝ => c j * M j * (sin (w j * θ) ^ 2 / (1 - cos θ))) ν :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hπ).mp (intervalIntegrable_sin_sq _)).const_mul _
  have j2 (j : κ) : Integrable (fun θ : ℝ => Z * (-log |cos (w j * θ)| / (1 - cos θ))) ν :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hπ).mp
      (intervalIntegrable_log_cos (hw j))).const_mul _
  have hlow : ∫ θ, (∑ j, c j * M j * (sin (w j * θ) ^ 2 / (1 - cos θ)) -
      ∑ j, Z * (-log |cos (w j * θ)| / (1 - cos θ))) ∂ν ≤
        ∫ θ, ∫ x, density G β x * q x θ ∂μ ∂ν := by
    refine integral_mono_ae ((integrable_finsetSum _ fun j _ => j1 j).sub
      (integrable_finsetSum _ fun j _ => j2 j)) hprod.integral_prod_right ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_all_iff.mpr fun j => ae_cos_mul_ne_zero (hw j)] with θ hθ
    have h1 := expected_drop_ge hβ hβ0 hlog hpos hθ
    have h2 := div_le_div_of_nonneg_right h1 (one_sub_cos_nonneg θ)
    have h3 : ∫ x, density G β x * q x θ ∂μ = (∫ x in box R, density G β x *
        (log (MvPolynomial.eval x G) - log (MvPolynomial.eval (dil w θ x) G))) / (1 - cos θ) := by
      rw [← MeasureTheory.integral_div]
      simp only [hq, mul_div_assoc]; rfl
    rw [h3]
    refine le_trans (le_of_eq ?_) h2
    rw [add_div, Finset.sum_div, Finset.sum_mul, Finset.sum_div, ← sub_neg_eq_add,
      ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [integral_sub (integrable_finsetSum _ fun j _ => j1 j)
    (integrable_finsetSum _ fun j _ => j2 j), integral_finsetSum _ fun j _ => j1 j,
    integral_finsetSum _ fun j _ => j2 j] at hlow
  have e1 (j : κ) : ∫ θ, c j * M j * (sin (w j * θ) ^ 2 / (1 - cos θ)) ∂ν =
      2 * π * (w j * (c j * M j)) := by
    have := integral_sin_sq_div (w j)
    rw [intervalIntegral.integral_of_le hπ, inv_mul_eq_iff_eq_mul₀ (by positivity)] at this
    rw [MeasureTheory.integral_const_mul, this]; ring
  have e2 (j : κ) : ∫ θ, Z * (-log |cos (w j * θ)| / (1 - cos θ)) ∂ν = 2 * π * (w j * Z) := by
    have := integral_log_cos_div (hw j)
    rw [intervalIntegral.integral_of_le hπ, inv_mul_eq_iff_eq_mul₀ (by positivity)] at this
    rw [MeasureTheory.integral_const_mul, this]; ring
  simp only [e1, e2] at hlow
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at hlow
  have h2π : 0 < 2 * π := by positivity
  refine le_of_mul_le_mul_left ?_ h2π
  calc 2 * π * ∑ j, w j * (c j * M j) ≤ 2 * π * D * Z + 2 * π * ((∑ j, (w j : ℝ)) * Z) := by linarith
    _ = _ := by ring

omit [Fintype κ] in
theorem weightedTotalDegree_add_C_le {w : κ → ℕ} {G : MvPolynomial κ ℝ} {D : ℕ}
    (hG : G.weightedTotalDegree w ≤ D) (ε : ℝ) :
    (G + MvPolynomial.C ε).weightedTotalDegree w ≤ D := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact (MvPolynomial.le_weightedTotalDegree w h).trans hG
  · have : m = 0 := by
      by_contra h0
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, ite_eq_right h0] at h
      exact h rfl
    simp [this]

/-- **Proposition 3.3**, with separate constants for the box and the logarithmic drop. If
`βⱼ > 0` is continuous on `[-Rⱼ, Rⱼ]` with
`log βⱼ(yx) - log βⱼ(x) ≥ cⱼ (1 - y²) x²` for `|x| ≤ Rⱼ`, `|y| ≤ 1`, and `G ≥ 0` on the box has
weighted degree at most `D`, then `∑ⱼ wⱼ cⱼ ∫ Gβ xⱼ² ≤ (D + ∑ⱼ wⱼ) ∫ Gβ`. -/
theorem dilation {w : κ → ℕ} (hw : ∀ j, w j ≠ 0) {R c : κ → ℝ} {β : κ → ℝ → ℝ}
    {G : MvPolynomial κ ℝ} {D : ℕ} (hG : G.weightedTotalDegree w ≤ D)
    (hβ : ∀ j, ContinuousOn (β j) (Set.Icc (-R j) (R j)))
    (hβ0 : ∀ j x, |x| ≤ R j → 0 < β j x)
    (hlog : ∀ j x y, |x| ≤ R j → |y| ≤ 1 →
      c j * ((1 - y ^ 2) * x ^ 2) ≤ log (β j (y * x)) - log (β j x))
    (hnn : ∀ x ∈ box R, 0 ≤ MvPolynomial.eval x G) :
    ∑ j, w j * (c j * ∫ x in box R, density G β x * x j ^ 2) ≤
      (D + ∑ j, (w j : ℝ)) * ∫ x in box R, density G β x := by
  have i0 := integrableOn_box (continuousOn_density hβ G)
  have i1 := integrableOn_box (continuousOn_prod_box hβ)
  have k0 (j : κ) : IntegrableOn (fun x => density G β x * x j ^ 2) (box R) volume :=
    integrableOn_box ((continuousOn_density hβ G).mul ((continuous_apply j).pow 2).continuousOn)
  have k1 (j : κ) : IntegrableOn (fun x : κ → ℝ => (∏ j, β j (x j)) * x j ^ 2) (box R) volume :=
    integrableOn_box ((continuousOn_prod_box hβ).mul ((continuous_apply j).pow 2).continuousOn)
  have hden (ε : ℝ) (x : κ → ℝ) : density (G + MvPolynomial.C ε) β x =
      density G β x + ε * ∏ j, β j (x j) := by
    rw [density, density, map_add, MvPolynomial.eval_C]; ring
  have e0 (ε : ℝ) : ∫ x in box R, density (G + MvPolynomial.C ε) β x =
      (∫ x in box R, density G β x) + ε * ∫ x in box R, ∏ j, β j (x j) := by
    simp only [hden]
    rw [MeasureTheory.integral_add i0 (i1.const_mul ε), MeasureTheory.integral_const_mul]
  have e1 (ε : ℝ) (j : κ) : ∫ x in box R, density (G + MvPolynomial.C ε) β x * x j ^ 2 =
      (∫ x in box R, density G β x * x j ^ 2) +
        ε * ∫ x in box R, (∏ j, β j (x j)) * x j ^ 2 := by
    simp only [hden, add_mul, mul_assoc]
    rw [MeasureTheory.integral_add (k0 j) ((k1 j).const_mul ε), MeasureTheory.integral_const_mul]
  have hε (ε : ℝ) (h : 0 < ε) := dilation_of_pos hw (weightedTotalDegree_add_C_le hG ε) hβ hβ0 hlog
    fun x hx => by rw [map_add, MvPolynomial.eval_C]; linarith [hnn x hx]
  simp only [e0, e1] at hε
  have l1 : Tendsto (fun ε : ℝ => ∑ j, w j * (c j * ((∫ x in box R, density G β x * x j ^ 2) +
      ε * ∫ x in box R, (∏ j, β j (x j)) * x j ^ 2))) (𝓝[>] 0)
      (𝓝 (∑ j, w j * (c j * ((∫ x in box R, density G β x * x j ^ 2) +
      0 * ∫ x in box R, (∏ j, β j (x j)) * x j ^ 2)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun ε : ℝ => (D + ∑ j, (w j : ℝ)) * ((∫ x in box R, density G β x) +
      ε * ∫ x in box R, ∏ j, β j (x j))) (𝓝[>] 0)
      (𝓝 ((D + ∑ j, (w j : ℝ)) * ((∫ x in box R, density G β x) +
      0 * ∫ x in box R, ∏ j, β j (x j)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto l1 l2 (eventually_mem_nhdsWithin.mono fun ε h => hε ε h)
  simpa only [zero_mul, add_zero] using this

/-- **Proposition 3.3** as stated in the manuscript, with the box `∏ⱼ [-Nⱼ/2, Nⱼ/2]` and the
hypothesis (3.4). The manuscript's `Nⱼ ≥ 1` and `G ≢ 0` are not needed. -/
theorem dilation_proposition {w : κ → ℕ} (hw : ∀ j, 1 ≤ w j) {N : κ → ℝ}
    {β : κ → ℝ → ℝ} {G : MvPolynomial κ ℝ} {D : ℕ} (hG : G.weightedTotalDegree w ≤ D)
    (hβ : ∀ j, ContinuousOn (β j) (Set.Icc (-(N j / 2)) (N j / 2)))
    (hβ0 : ∀ j x, |x| ≤ N j / 2 → 0 < β j x)
    (hlog : ∀ j x y, |x| ≤ N j / 2 → |y| ≤ 1 →
      (1 - y ^ 2) * x ^ 2 / (2 * N j) ≤ log (β j (y * x)) - log (β j x))
    (hnn : ∀ x : κ → ℝ, (∀ j, |x j| ≤ N j / 2) → 0 ≤ MvPolynomial.eval x G) :
    ∫ x in Set.pi Set.univ fun j => Set.Icc (-(N j / 2)) (N j / 2),
        MvPolynomial.eval x G * (∏ j, β j (x j)) * ∑ j, w j * x j ^ 2 / (2 * N j) ≤
      (D + ∑ j, (w j : ℝ)) * ∫ x in Set.pi Set.univ fun j => Set.Icc (-(N j / 2)) (N j / 2),
        MvPolynomial.eval x G * ∏ j, β j (x j) := by
  have h := dilation (R := fun j => N j / 2) (c := fun j => 1 / (2 * N j))
    (fun j => (Nat.one_le_iff_ne_zero.mp (hw j))) hG hβ hβ0
    (fun j x y hx hy => (le_of_eq (by ring)).trans (hlog j x y hx hy))
    (fun x hx => hnn x (mem_box.mp hx))
  refine le_trans (le_of_eq ?_) h
  change ∫ x in box fun j => N j / 2, density G β x * _ = _
  simp only [Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    congr 1; ext x; ring
  · intro j _
    exact integrableOn_box ((continuousOn_density hβ G).mul (by fun_prop))

end Paper1Signs
