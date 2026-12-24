module

public import Paper1WeightedSigns.TestDegree
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-!
# The reduction to positivity: Proposition 2.2 in full

`criterion` is Proposition 2.2 for `m = k + 1`: for `d < m` the following are equivalent.

* (a) `Λ_m(f) ≥ 0` for every nonnegative `f` of degree at most `d` on `𝕋^(m-1)`.
* (b) A Borel probability measure on the hyperplanes `xᵢ = 0` of `𝕋ᵐ` has vanishing Fourier
  coefficients for `0 < |n|₁ ≤ d`.
* (c) `d*(m, 0) > d`.

(a) ⇒ (c) and (c) ⇒ (b) are in `LowerBound.lean`. The implication (b) ⇒ (a) is
`positivity_of_measure`. As in the manuscript, one of the zero coordinates of `x` is drawn uniformly
and deleted, and the result is averaged over all orders of the coordinates. `deleted μ g` is the
resulting functional `g ↦ k! E g(y)`, written as a finite sum of integrals against `μ`. The identity
`sum_deleted_char` and the recurrence `(m - s) γ_s + s γ_{s-1} = 0` give
`E e(n · y) = γ_{|supp n|}` by induction on `|supp n|`.

`supportFunctional_eq_integral` is the second assertion of Lemma 2.1 for `Λ_m` and `Ψ_f` as defined
in (2.3).
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open MeasureTheory UnitAddTorus Finset
open scoped ENNReal Nat

variable {k d m : ℕ}

/-! ### Lemma 2.1 for `Λ_m` and `Ψ_f` -/

/-- (2.3): `Ψ_f(t) = ∑ₙ f̂(n) (-t)^|supp n|`. -/
def psi (f : UnitAddTorus (Fin k) → ℝ) (t : ℝ) : ℝ :=
  (∑' n, fcoeff (fun x => (f x : ℂ)) n * (((-t) ^ suppCard n : ℝ) : ℂ)).re

/-- **Lemma 2.1**, second assertion: `Λ_m(f) = m ∫₀^∞ Ψ_f(t) (1+t)^{-m-1} dt` for every
trigonometric polynomial `f` on `𝕋^(m-1)`, where `m = k + 1`. -/
theorem supportFunctional_eq_integral {f : UnitAddTorus (Fin k) → ℝ} (hf : IsTrigPoly d f) :
    supportFunctional f =
      (k + 1 : ℕ) * ∫ t in Set.Ioi (0 : ℝ), psi f t * ((1 + t) ^ (k + 1 + 1))⁻¹ := by
  obtain ⟨T, c, -, -, hexp⟩ := exists_expansion hf
  have h1 (t : ℝ) : psi f t = (psiPoly T c).eval t := by
    rw [psi, tsum_fcoeff_mul T id c hexp, Complex.re_sum, eval_psiPoly]
    exact sum_congr rfl fun n _ => Complex.re_mul_ofReal _ _
  simp only [h1]
  rw [supportFunctional_eq T id c hexp]
  refine sum_gam_eq_integral c fun n _ => ?_
  have : suppCard n ≤ k := (card_filter_le _ _).trans (by simp)
  omega

/-! ### Deleting a zero coordinate -/

open Classical in
/-- The probability that the coordinate `j` is chosen when one of the zero coordinates of `x` is
chosen uniformly. -/
def pick (j : Fin m) (x : UnitAddTorus (Fin m)) : ℝ :=
  if x j = 0 then ((univ.filter fun i => x i = 0).card : ℝ)⁻¹ else 0

theorem pick_nonneg (j : Fin m) (x : UnitAddTorus (Fin m)) : 0 ≤ pick j x := by
  unfold pick; split_ifs <;> positivity

theorem sum_pick {x : UnitAddTorus (Fin m)} (h : ∃ i, x i = 0) : ∑ j, pick j x = 1 := by
  classical
  obtain ⟨i, hi⟩ := h
  have h1 : ((univ.filter fun i => x i = 0).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩).ne'
  simp only [pick]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  convert mul_inv_cancel₀ h1

theorem pick_le_one (j : Fin m) (x : UnitAddTorus (Fin m)) : pick j x ≤ 1 := by
  by_cases h : x j = 0
  · rw [← sum_pick ⟨j, h⟩]
    exact single_le_sum (fun i _ => pick_nonneg i x) (mem_univ j)
  · simp [pick, h]

theorem measurable_pick (j : Fin m) : Measurable (pick j) := by
  classical
  have h1 (i : Fin m) : MeasurableSet {x : UnitAddTorus (Fin m) | x i = 0} :=
    (isClosed_eq (continuous_apply i) continuous_const).measurableSet
  have h2 : (pick j : UnitAddTorus (Fin m) → ℝ) = fun x =>
      if x j = 0 then (∑ i, if x i = 0 then (1 : ℝ) else 0)⁻¹ else 0 := by
    funext x
    simp only [pick, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [h2]
  exact Measurable.ite (h1 j) (Finset.measurable_sum _ fun i _ =>
    Measurable.ite (h1 i) measurable_const measurable_const).inv measurable_const

theorem integrable_pick_mul (μ : Measure (UnitAddTorus (Fin m))) [IsFiniteMeasure μ] (j : Fin m)
    {g : UnitAddTorus (Fin m) → ℂ} (hg : Continuous g) :
    Integrable (fun x => (pick j x : ℂ) * g x) μ := by
  refine (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).bdd_mul
    (c := 1) (Complex.measurable_ofReal.comp (measurable_pick j)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (pick_nonneg j x)]
  exact pick_le_one j x

/-- `k! E g(y)`, where `y` is obtained from a point `x` with law `μ` by putting its coordinates in
uniformly random order and deleting a uniformly random zero coordinate. In the sum over the orders
`π` the deleted coordinate is `π 0`. -/
def deleted (μ : Measure (UnitAddTorus (Fin (k + 1)))) (g : UnitAddTorus (Fin k) → ℂ) : ℂ :=
  ∑ π : Equiv.Perm (Fin (k + 1)), ∫ x, (pick (π 0) x : ℂ) * g (fun l => x (π l.succ)) ∂μ

theorem mFourier_comp_perm (σ : Equiv.Perm (Fin m)) (n : Fin m → ℤ) (x : UnitAddTorus (Fin m)) :
    mFourier n (fun j => x (σ j)) = mFourier (fun j => n (σ.symm j)) x := by
  change ∏ j, AddCircle.fourier (n j) (x (σ j)) = ∏ j, AddCircle.fourier (n (σ.symm j)) (x j)
  rw [← Equiv.prod_comp σ fun j => AddCircle.fourier (n (σ.symm j)) (x j)]
  simp only [Equiv.symm_apply_apply]

theorem l1_comp_perm (σ : Equiv.Perm (Fin m)) (n : Fin m → ℤ) : l1 (fun j => n (σ j)) = l1 n :=
  Equiv.sum_comp σ fun j => (n j).natAbs

theorem suppCard_comp_perm (σ : Equiv.Perm (Fin m)) (n : Fin m → ℤ) :
    suppCard (fun j => n (σ j)) = suppCard n := by
  simp only [suppCard, card_filter]
  exact Equiv.sum_comp σ fun j => if n j ≠ 0 then 1 else 0

/-- The frequency that remains when the entry `i` of `N` is deleted: the entry `0` is put in its
place. -/
def del (i : Fin (k + 1)) (N : Fin (k + 1) → ℤ) : Fin k → ℤ :=
  fun l => N (Equiv.swap 0 i l.succ)

theorem suppCard_del (i : Fin (k + 1)) (N : Fin (k + 1) → ℤ) :
    suppCard N = (if N i ≠ 0 then 1 else 0) + suppCard (del i N) := by
  rw [← suppCard_comp_perm (Equiv.swap 0 i) N, suppCard_removeNth 0]
  simp only [Equiv.swap_apply_left]
  rfl

theorem l1_del_le (i : Fin (k + 1)) (N : Fin (k + 1) → ℤ) : l1 (del i N) ≤ l1 N := by
  rw [← l1_comp_perm (Equiv.swap 0 i) N]
  exact l1_removeNth_le 0 fun j => N (Equiv.swap 0 i j)

theorem deleted_del (μ : Measure (UnitAddTorus (Fin (k + 1)))) (i : Fin (k + 1))
    (N : Fin (k + 1) → ℤ) : deleted μ (mFourier (del i N)) =
      ∑ π : Equiv.Perm (Fin (k + 1)), ∫ x, (pick (π i) x : ℂ) * mFourier N (fun j => x (π j)) ∂μ := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap 0 i)), deleted]
  refine sum_congr rfl fun π _ => integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  by_cases h : x (π 0) = 0
  · congr 1
    rw [mFourier_comp_perm (Equiv.swap 0 i) N fun j => x (π j), Equiv.symm_swap]
    change _ = ∏ j, AddCircle.fourier (N (Equiv.swap 0 i j)) (x (π j))
    rw [Fin.prod_univ_succ, h, AddCircle.fourier_eval_zero, one_mul]
    rfl
  · simp [pick, h]

/-- Averaging `e(N · x)` over the order of the coordinates and over the deleted coordinate. -/
theorem sum_deleted_char (μ : Measure (UnitAddTorus (Fin (k + 1)))) [IsProbabilityMeasure μ]
    (h0 : ∀ᵐ x ∂μ, ∃ i, x i = 0)
    (hn : ∀ n : Fin (k + 1) → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂μ = 0)
    {N : Fin (k + 1) → ℤ} (hN : l1 N ≤ d) :
    ∑ i, deleted μ (mFourier (del i N)) = if N = 0 then (((k + 1)! : ℕ) : ℂ) else 0 := by
  simp only [deleted_del]
  rw [sum_comm]
  have h1 (π : Equiv.Perm (Fin (k + 1))) :
      ∑ i, ∫ x, (pick (π i) x : ℂ) * mFourier N (fun j => x (π j)) ∂μ =
        if N = 0 then 1 else 0 := by
    have hc : Continuous fun x : UnitAddTorus (Fin (k + 1)) => mFourier N (fun j => x (π j)) :=
      (mFourier N).continuous.comp (by fun_prop)
    rw [← integral_finsetSum _ fun i _ => integrable_pick_mul μ (π i) hc]
    have h2 : ∀ᵐ x ∂μ, ∑ i, (pick (π i) x : ℂ) * mFourier N (fun j => x (π j)) =
        mFourier (fun j => N (π.symm j)) x := h0.mono fun x hx => by
      rw [← sum_mul, ← mFourier_comp_perm, Equiv.sum_comp π fun i => (pick i x : ℂ),
        ← Complex.ofReal_sum, sum_pick hx, Complex.ofReal_one, one_mul]
    rw [integral_congr_ae h2]
    split_ifs with h
    · subst h
      change ∫ x, mFourier 0 x ∂μ = 1
      simp only [mFourier_zero, one_apply]
      simp
    · refine hn _ (fun h3 => h ?_) ((l1_comp_perm π.symm N).trans_le hN)
      funext j
      simpa using congrFun h3 (π j)
  rw [sum_congr rfl fun π _ => h1 π, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]
  split_ifs <;> simp

/-- The law of `y` has the moments `γ_{|supp n|}` for `|n|₁ ≤ d`. -/
theorem deleted_char (μ : Measure (UnitAddTorus (Fin (k + 1)))) [IsProbabilityMeasure μ]
    (h0 : ∀ᵐ x ∂μ, ∃ i, x i = 0)
    (hn : ∀ n : Fin (k + 1) → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂μ = 0)
    (n : Fin k → ℤ) (hl : l1 n ≤ d) :
    deleted μ (mFourier n) = ((k ! * gam (k + 1) (suppCard n) : ℝ) : ℂ) := by
  induction hs : suppCard n using Nat.strong_induction_on generalizing n with
  | _ s ih =>
  let N : Fin (k + 1) → ℤ := Fin.cons 0 n
  have hN0 : N 0 = 0 := rfl
  have hNs : suppCard N = s := by
    rw [suppCard_removeNth 0, hN0, ite_eq_right (by simp), zero_add, ← hs]
    rfl
  have hNl : l1 N ≤ d := by
    rw [l1, Fin.sum_univ_succ, hN0, Int.natAbs_zero, zero_add]
    exact hl
  have hsk : s ≤ k := by rw [← hs]; exact (card_filter_le _ _).trans (by simp)
  have h1 (i : Fin (k + 1)) : deleted μ (mFourier (del i N)) =
      if N i ≠ 0 then ((k ! * gam (k + 1) (s - 1) : ℝ) : ℂ) else deleted μ (mFourier n) := by
    have h2 := suppCard_del i N
    split_ifs with h
    · rw [ite_eq_left h, hNs] at h2
      exact ih (s - 1) (by omega) _ ((l1_del_le i N).trans hNl) (by omega)
    · have h3 : del i N = n := by
        funext l
        rw [del, ← Fin.cons_succ (α := fun _ => ℤ) 0 n l]
        rcases eq_or_ne l.succ i with h4 | h4
        · rw [h4, Equiv.swap_apply_right]
          exact hN0.trans (not_not.mp h).symm
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero l) h4]
      rw [h3]
  have h4 : ((univ.filter fun i => ¬ N i ≠ 0).card : ℝ) = ((k + 1 : ℕ) : ℝ) - s := by
    have := card_filter_add_card_filter_not (s := univ) fun i : Fin (k + 1) => N i ≠ 0
    rw [card_univ, Fintype.card_fin, ← suppCard, hNs] at this
    have h5 : (s : ℝ) + ((univ.filter fun i => ¬ N i ≠ 0).card : ℝ) = (k + 1 : ℕ) := by
      exact_mod_cast this
    linarith
  have h5 := sum_deleted_char μ h0 hn hNl
  simp only [h1] at h5
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← suppCard, hNs,
    ← Complex.ofReal_natCast (univ.filter _).card, h4] at h5
  have hks : ((k + 1 : ℕ) : ℝ) - s ≠ 0 := by
    have : (s : ℝ) < (k + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le hsk
    linarith
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hks) ?_
  rcases Nat.eq_zero_or_pos s with h6 | h6
  · have h7 : N = 0 := suppCard_eq_zero.mp (hNs.trans h6)
    rw [ite_eq_left h7] at h5
    subst h6
    simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero] at h5 ⊢
    rw [h5, Nat.factorial_succ]
    simp [gam]
  · have h7 : N ≠ 0 := fun h => by
      rw [suppCard_eq_zero.mpr h] at hNs
      omega
    rw [ite_eq_right h7] at h5
    have h8 := gam_averaging (m := k + 1) h6 (Nat.lt_succ_of_le hsk)
    have h9 := congrArg (Complex.ofReal) h8
    push_cast at h5 h9 ⊢
    linear_combination h5 - (k ! : ℂ) * h9

/-- The functional `Λ_m` is `k!⁻¹ deleted μ` on polynomials of degree at most `d`. -/
theorem factorial_mul_supportFunctional (μ : Measure (UnitAddTorus (Fin (k + 1))))
    [IsProbabilityMeasure μ] (h0 : ∀ᵐ x ∂μ, ∃ i, x i = 0)
    (hn : ∀ n : Fin (k + 1) → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂μ = 0)
    {f : UnitAddTorus (Fin k) → ℝ} (hf : IsTrigPoly d f) :
    k ! * supportFunctional f = ∑ π : Equiv.Perm (Fin (k + 1)),
      ∫ x, pick (π 0) x * f (fun l => x (π l.succ)) ∂μ := by
  obtain ⟨T, c, -, hT, hexp⟩ := exists_expansion hf
  have h1 : deleted μ (fun y => (f y : ℂ)) = ∑ n ∈ T, c n * deleted μ (mFourier n) := by
    simp only [deleted, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun π _ => ?_
    have hc (n : Fin k → ℤ) : Continuous fun x : UnitAddTorus (Fin (k + 1)) =>
        mFourier n (fun l => x (π l.succ)) := (mFourier n).continuous.comp (by fun_prop)
    have h2 (x : UnitAddTorus (Fin (k + 1))) :
        (pick (π 0) x : ℂ) * (f (fun l => x (π l.succ)) : ℂ) =
          ∑ n ∈ T, c n * ((pick (π 0) x : ℂ) * mFourier n (fun l => x (π l.succ))) := by
      rw [hexp, mul_sum]
      exact sum_congr rfl fun n _ => by ring
    simp only [h2]
    rw [integral_finsetSum _ fun n _ => (integrable_pick_mul μ (π 0) (hc n)).const_mul (c n)]
    exact sum_congr rfl fun n _ => integral_const_mul _ _
  have h2 : deleted μ (fun y => (f y : ℂ)) = ((∑ π : Equiv.Perm (Fin (k + 1)),
      ∫ x, pick (π 0) x * f (fun l => x (π l.succ)) ∂μ : ℝ) : ℂ) := by
    rw [deleted, Complex.ofReal_sum]
    refine sum_congr rfl fun π _ => ?_
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [← Complex.ofReal_re (∑ π, _), ← h2, h1, Complex.re_sum, supportFunctional_eq T id c hexp,
    mul_sum]
  refine sum_congr rfl fun n hnT => ?_
  rw [deleted_char μ h0 hn n (hT n hnT), Complex.re_mul_ofReal, id_eq]
  ring

/-- **Proposition 2.2, (b) ⇒ (a)**, with `m = k + 1`: a Borel probability measure carried by
`⋃ᵢ {xᵢ = 0}` whose Fourier coefficients of length `1, …, d` vanish makes `Λ_m` nonnegative on
nonnegative polynomials of degree at most `d`. -/
theorem positivity_of_measure (μ : Measure (UnitAddTorus (Fin (k + 1)))) [IsProbabilityMeasure μ]
    (h0 : ∀ᵐ x ∂μ, ∃ i, x i = 0)
    (hn : ∀ n : Fin (k + 1) → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂μ = 0)
    {f : UnitAddTorus (Fin k) → ℝ} (hf : IsTrigPoly d f) (hnn : ∀ x, 0 ≤ f x) :
    0 ≤ supportFunctional f := by
  refine nonneg_of_mul_nonneg_right (a := (k ! : ℝ)) ?_ (by positivity)
  rw [factorial_mul_supportFunctional μ h0 hn hf]
  exact sum_nonneg fun π _ => integral_nonneg fun x => mul_nonneg (pick_nonneg _ x) (hnn _)

/-! ### Proposition 2.2 -/

/-- **Proposition 2.2**, with `m = k + 1` and `d < m`. The three statements are (a), (b) and (c) of
the manuscript, in this order. -/
theorem criterion (hdk : d ≤ k) : List.TFAE [
    ∀ f : UnitAddTorus (Fin k) → ℝ, IsTrigPoly d f → (∀ x, 0 ≤ f x) → 0 ≤ supportFunctional f,
    ∃ μ : Measure (UnitAddTorus (Fin (k + 1))), IsProbabilityMeasure μ ∧
      μ {x | ∃ i, x i = 0} = 1 ∧
      ∀ n : Fin (k + 1) → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂μ = 0,
    (d : ℕ∞) < dStar (k + 1) 0] := by
  tfae_have 1 → 3 := fun h => lt_dStar_iff.mpr fun ⟨P, hP, ht⟩ =>
    absurd ht.mean_pos <| not_lt.mpr <| integral_nonpos_of_positivity hdk h hP
      fun x ⟨i, hi⟩ => ht.nonpos x ⟨i, by simp [hi]⟩
  tfae_have 3 → 2 := fun h => by
    obtain ⟨N, x, w, hw, hw1, hx, hn⟩ := exists_cubature (succ_le_dStar_iff.mpr (lt_dStar_iff.mp h))
    exact measure_of_cubature hw hw1 hx hn
  tfae_have 2 → 1 := fun ⟨μ, hμ, hH, hn⟩ f hf hnn =>
    positivity_of_measure μ (ae_hyp_iff.mpr hH) hn hf hnn
  tfae_finish

/-- **Proposition 2.2**, additional assertions: if `d*(m, 0) > d`, then `d*(m, r) > d` for all radii
`r ≥ 0`, and the measure in (b) can be chosen finitely supported. This holds for every `m`. -/
theorem criterion_supplement (h : (d : ℕ∞) < dStar m 0) :
    (∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → (d : ℕ∞) < dStar m r) ∧
      ∃ (N : ℕ) (x : Fin N → UnitAddTorus (Fin m)) (w : Fin N → ℝ), (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧ (∀ i, ∃ j, x i j = 0) ∧
        ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∑ i, (w i : ℂ) * mFourier n (x i) = 0 :=
  ⟨fun _ hr => h.trans_le (dStar_mono_radii hr),
    exists_cubature (succ_le_dStar_iff.mpr (lt_dStar_iff.mp h))⟩

end Paper1Signs
