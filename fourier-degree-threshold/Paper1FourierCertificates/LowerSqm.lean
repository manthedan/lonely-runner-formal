module

public import Paper1FourierCertificates.UpperAsymptotic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Theorem 1.3 (ii): the lower bound `(1 - ε) m / log m` for square-minus-majorant tests

Let `(A, Q₁, …, Q_m)` be a square-minus-majorant test of cost at most `d` and let `A` have degree at
most `e`. Section 5.3 proves (5.7),

`√(m - e) ≤ √(2d + 1) + √(2 H_e e)`,

by comparing two bounds for `∑ᵢ ∫ |A|_{xᵢ = 0}|²`. As elsewhere in this package the restriction to
`xᵢ = 0` is a function on `𝕋ᵐ` that does not depend on `xᵢ`, here `x ↦ A (update x i 0)`. -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus Finset Filter
open Taper (box slice mem_slice sum_box_eq char_update sum_Icc_symm)
open scoped ENNReal Topology

variable {m : ℕ}

/-! ### Finite Fourier sums -/

/-- `∑_{n ∈ N} a(n) e(n · x)`. -/
def charSum (N : Finset (Fin m → ℤ)) (a : (Fin m → ℤ) → ℂ) (x : UnitAddTorus (Fin m)) : ℂ :=
  ∑ n ∈ N, a n * mFourier n x

theorem continuous_charSum (N : Finset (Fin m → ℤ)) (a : (Fin m → ℤ) → ℂ) :
    Continuous (charSum N a) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (mFourier n).continuous

theorem natAbs_le_l1 (n : Fin m → ℤ) (i : Fin m) : (n i).natAbs ≤ l1 n :=
  Finset.single_le_sum (f := fun i => (n i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem mem_box_of_l1 {n : Fin m → ℤ} {e : ℕ} (h : l1 n ≤ e) : n ∈ box m e := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have := (natAbs_le_l1 n i).trans h
  omega

/-- A trigonometric polynomial of degree at most `e` is a finite Fourier sum over `box m e` whose
coefficients vanish for `|n|₁ > e`. -/
theorem exists_charSum {e : ℕ} {A : UnitAddTorus (Fin m) → ℂ} (hA : A ∈ trigSpan m e) :
    ∃ a : (Fin m → ℤ) → ℂ, (∀ n, a n ≠ 0 → l1 n ≤ e) ∧ A = charSum (box m e) a := by
  rw [trigSpan, Finsupp.mem_span_image_iff_linearCombination] at hA
  obtain ⟨a, ha, rfl⟩ := hA
  have hs (n : Fin m → ℤ) (hn : a n ≠ 0) : l1 n ≤ e := ha (Finsupp.mem_support_iff.mpr hn)
  refine ⟨a, hs, ?_⟩
  ext x
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, charSum]
  refine Finset.sum_subset (fun n hn => mem_box_of_l1 (hs n (Finsupp.mem_support_iff.mp hn)))
    fun n _ hn => ?_
  rw [Finsupp.notMem_support_iff.mp hn, zero_smul, Pi.zero_apply]

theorem coeff_charSum (N : Finset (Fin m → ℤ)) (a : (Fin m → ℤ) → ℂ) (k : Fin m → ℤ) :
    mFourierCoeff (charSum N a) k = if k ∈ N then a k else 0 := by
  have hi (n : Fin m → ℤ) : Integrable (fun x => a n * mFourier (-k + n) x) (haar m) :=
    integrable_of_continuous (continuous_const.mul (mFourier _).continuous)
  have e (x : UnitAddTorus (Fin m)) : mFourier (-k) x * charSum N a x =
      ∑ n ∈ N, a n * mFourier (-k + n) x := by
    rw [charSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [mFourier_add]; ring
  rw [coeff_eq]
  simp only [e]
  rw [integral_finsetSum _ fun n _ => hi n]
  simp only [integral_const_mul, integral_char, neg_add_eq_zero, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq N k a

/-- Parseval's identity for a finite Fourier sum with complex coefficients. -/
theorem integral_norm_sq_charSum (N : Finset (Fin m → ℤ)) (a : (Fin m → ℤ) → ℂ) :
    ∫ x, ‖charSum N a x‖ ^ 2 ∂haar m = ∑ n ∈ N, ‖a n‖ ^ 2 := by
  have hi (n : Fin m → ℤ) : Integrable (fun x => (starRingEnd ℂ) (a n) *
      (mFourier (-n) x * charSum N a x)) (haar m) :=
    integrable_of_continuous (continuous_const.mul
      ((mFourier _).continuous.mul (continuous_charSum N a)))
  have e (x : UnitAddTorus (Fin m)) : ((‖charSum N a x‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ N, (starRingEnd ℂ) (a n) * (mFourier (-n) x * charSum N a x) := by
    push_cast
    rw [← Complex.conj_mul']
    conv_lhs => rw [charSum, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by rw [map_mul, mFourier_neg, charSum]; ring
  have h : ((∫ x, ‖charSum N a x‖ ^ 2 ∂haar m : ℝ) : ℂ) = ((∑ n ∈ N, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [e]
    rw [integral_finsetSum _ fun n _ => hi n]
    push_cast
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_const_mul, ← coeff_eq, coeff_charSum, ite_eq_left hn, Complex.conj_mul']
  exact_mod_cast h

/-! ### Restriction to `xᵢ = 0` -/

theorem continuous_pin (i : Fin m) :
    Continuous fun x : UnitAddTorus (Fin m) => Function.update x i 0 :=
  continuous_id.update i continuous_const

/-- `e((n + l eᵢ) · x)` at `xᵢ = 0`, for `nᵢ = 0`. -/
theorem char_update_pin {n : Fin m → ℤ} {i : Fin m} (hn : n i = 0) (l : ℤ)
    (x : UnitAddTorus (Fin m)) :
    mFourier (Function.update n i l) (Function.update x i 0) = mFourier n x := by
  rw [char_update hn, Function.update_self, AddCircle.fourier_eval_zero, one_mul]
  change ∏ k, AddCircle.fourier (n k) (Function.update x i 0 k) = ∏ k, AddCircle.fourier (n k) (x k)
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · subst hk; rw [hn, AddCircle.fourier_zero, AddCircle.fourier_zero]
  · rw [Function.update_of_ne hk]

/-- The coefficient at `n` (with `nᵢ = 0`) of the restriction to `xᵢ = 0` is `∑_ℓ a(n + ℓ eᵢ)`. -/
theorem charSum_pin (e : ℕ) (a : (Fin m → ℤ) → ℂ) (i : Fin m) (x : UnitAddTorus (Fin m)) :
    charSum (box m e) a (Function.update x i 0) =
      charSum (slice e i) (fun n => ∑ l ∈ Icc (-(e : ℤ)) e, a (Function.update n i l)) x := by
  rw [charSum, charSum, sum_box_eq e i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [char_update_pin (mem_slice.mp hn).1]

/-- `Q̄ᵢ(0) ≤ (2d + 1) ∫ Q` for a nonnegative trigonometric polynomial `Q` of degree at most `d`:
the `2d + 1` coefficients that contribute are at most `∫ Q` in absolute value. -/
theorem integral_pin_le {d : ℕ} {Q : UnitAddTorus (Fin m) → ℝ} (hQ : IsTrigPoly d Q)
    (h0 : ∀ x, 0 ≤ Q x) (i : Fin m) :
    ∫ x, Q (Function.update x i 0) ∂haar m ≤ (2 * d + 1) * ∫ x, Q x ∂haar m := by
  obtain ⟨a, ha, hQa⟩ := exists_charSum hQ
  have hI : 0 ≤ ∫ x, Q x ∂haar m := integral_nonneg h0
  have hle (n : Fin m → ℤ) : ‖a n‖ ≤ ∫ x, Q x ∂haar m := by
    by_cases hn : a n = 0
    · rw [hn, norm_zero]; exact hI
    · have h := coeff_charSum (box m d) a n
      rw [ite_eq_left (mem_box_of_l1 (ha n hn)), ← hQa, coeff_eq] at h
      rw [← h]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have h1 : ‖mFourier (-n) x‖ = 1 := by
        change ‖∏ k, AddCircle.fourier ((-n) k) (x k)‖ = 1
        rw [norm_prod]
        exact Finset.prod_eq_one fun k _ => by simp [AddCircle.fourier_apply]
      change ‖mFourier (-n) x * (Q x : ℂ)‖ = Q x
      rw [norm_mul, h1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
  have hz : (0 : Fin m → ℤ) ∈ slice d i := by
    rw [mem_slice]
    exact ⟨rfl, fun k _ => by simp only [Pi.zero_apply, Finset.mem_Icc]; omega⟩
  have h : ((∫ x, Q (Function.update x i 0) ∂haar m : ℝ) : ℂ) =
      ∑ l ∈ Icc (-(d : ℤ)) d, a (Function.update 0 i l) := by
    rw [← integral_complex_ofReal]
    have e (x : UnitAddTorus (Fin m)) : ((Q (Function.update x i 0) : ℝ) : ℂ) =
        mFourier (-0) x * charSum (slice d i)
          (fun n => ∑ l ∈ Icc (-(d : ℤ)) d, a (Function.update n i l)) x := by
      rw [← charSum_pin, ← hQa, neg_zero, mFourier_zero, one_apply, one_mul]
    simp only [e]
    rw [← coeff_eq, coeff_charSum, ite_eq_left hz]
  calc ∫ x, Q (Function.update x i 0) ∂haar m
      ≤ ‖((∫ x, Q (Function.update x i 0) ∂haar m : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]; exact Real.le_norm_self _
    _ ≤ ∑ l ∈ Icc (-(d : ℤ)) d, ‖a (Function.update 0 i l)‖ := by rw [h]; exact norm_sum_le _ _
    _ ≤ (Icc (-(d : ℤ)) d).card • ∫ x, Q x ∂haar m :=
        Finset.sum_le_card_nsmul _ _ _ fun l _ => hle _
    _ = (2 * d + 1) * ∫ x, Q x ∂haar m := by
        rw [Int.card_Icc, nsmul_eq_mul, show ((d : ℤ) + 1 - -(d : ℤ)).toNat = 2 * d + 1 by omega]
        push_cast; rfl

/-- The upper bound (5.8): `∑ᵢ ∫ |A|_{xᵢ = 0}|² ≤ 2d + 1`. -/
theorem IsSqm.sum_pin_le {d : ℕ} {r : Fin m → ℝ} {A : UnitAddTorus (Fin m) → ℂ}
    {Q : Fin m → UnitAddTorus (Fin m) → ℝ} (h : IsSqm d r A Q) (hr : ∀ i, 0 ≤ r i) :
    ∑ i, ∫ x, ‖A (Function.update x i 0)‖ ^ 2 ∂haar m ≤ 2 * d + 1 := by
  obtain ⟨e, -, hA⟩ := h.trig_square
  have hAc : Continuous A := continuous_of_mem (trigSpan_le _ hA)
  have hQc (i : Fin m) : Continuous (Q i) := by
    have := Complex.continuous_re.comp (continuous_of_mem (trigSpan_le _ (h.trig_majorant i)))
    exact this
  have hint {f : UnitAddTorus (Fin m) → ℝ} (hf : Continuous f) : Integrable f (haar m) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h1 (i : Fin m) : ∫ x, ‖A (Function.update x i 0)‖ ^ 2 ∂haar m ≤
      (2 * d + 1) * ∫ x, Q i x ∂haar m := by
    refine le_trans ?_ (integral_pin_le (h.trig_majorant i) (h.nonneg i) i)
    refine integral_mono (hint ((hAc.comp (continuous_pin i)).norm.pow 2))
      (hint ((hQc i).comp (continuous_pin i))) fun x => ?_
    exact h.majorant i _ (by rw [Function.update_self, norm_zero]; exact hr i)
  have h2 : ∑ i, ∫ x, Q i x ∂haar m ≤ 1 := by
    have hg := h.gap
    have hA2 : Integrable (fun x => ‖A x‖ ^ 2) (haar m) := hint (hAc.norm.pow 2)
    rw [integral_sub hA2 (integrable_finsetSum _ fun i _ => hint (hQc i)),
      integral_finsetSum _ fun i _ => hint (hQc i), h.normalized] at hg
    linarith
  calc ∑ i, ∫ x, ‖A (Function.update x i 0)‖ ^ 2 ∂haar m
      ≤ (2 * d + 1) * ∑ i, ∫ x, Q i x ∂haar m := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => h1 i
    _ ≤ (2 * d + 1) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * d + 1 := mul_one _

/-! ### The lower bound for the restrictions -/

/-- The triangle inequality in `ℓ²` over a finite set. -/
theorem sqrt_sum_le {ι : Type*} (s : Finset ι) (u w : ι → ℂ) :
    √(∑ i ∈ s, ‖u i‖ ^ 2) ≤ √(∑ i ∈ s, ‖w i‖ ^ 2) + √(∑ i ∈ s, ‖w i - u i‖ ^ 2) := by
  have hn (f : ι → ℂ) : √(∑ i ∈ s, ‖f i‖ ^ 2) =
      ‖(WithLp.toLp 2 fun i : s => f i : EuclideanSpace ℂ s)‖ := by
    rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort s fun i => ‖f i‖ ^ 2]
  rw [hn u, hn w, hn fun i => w i - u i]
  have e : (WithLp.toLp 2 fun i : s => w i - u i : EuclideanSpace ℂ s) =
      (WithLp.toLp 2 fun i : s => w i) - (WithLp.toLp 2 fun i : s => u i) := rfl
  rw [e]
  exact norm_le_norm_add_norm_sub _ _

theorem slice_eq_filter (e : ℕ) (i : Fin m) : slice e i = (box m e).filter fun n => n i = 0 := by
  ext n
  simp only [mem_slice, Finset.mem_filter, box, Fintype.mem_piFinset]
  refine ⟨fun h => ⟨fun k => ?_, h.1⟩, fun h => ⟨h.2, fun k _ => h.1 k⟩⟩
  by_cases hk : k = i
  · subst hk; rw [h.1, Finset.mem_Icc]; omega
  · exact h.2 k hk

/-- `∑_{|ℓ| ≤ e} 1 / |ℓ| = 2 H_e`, where the term `ℓ = 0` is zero. -/
theorem sum_inv_natAbs (e : ℕ) :
    ∑ l ∈ Icc (-(e : ℤ)) e, ((l.natAbs : ℝ))⁻¹ = 2 * Taper.H e := by
  rw [sum_Icc_symm, Taper.H]
  push_cast
  rw [Finset.mul_sum, inv_zero, zero_add]
  exact Finset.sum_congr rfl fun j _ => by rw [Int.natAbs_neg, Int.natAbs_natCast]; ring

/-- The Cauchy-Schwarz step: `|∑_{ℓ ≠ 0} b(ℓ)|² ≤ 2 H_e ∑_ℓ |ℓ| |b(ℓ)|²`. -/
theorem norm_sq_sum_sub_le (e : ℕ) (b : ℤ → ℂ) :
    ‖∑ l ∈ Icc (-(e : ℤ)) e, b l - b 0‖ ^ 2 ≤
      2 * Taper.H e * ∑ l ∈ Icc (-(e : ℤ)) e, (l.natAbs : ℝ) * ‖b l‖ ^ 2 := by
  have h0 : (0 : ℤ) ∈ Icc (-(e : ℤ)) e := by rw [Finset.mem_Icc]; omega
  rw [← Finset.add_sum_erase _ _ h0, add_sub_cancel_left, ← sum_inv_natAbs]
  have hsub : (Icc (-(e : ℤ)) e).erase 0 ⊆ Icc (-(e : ℤ)) e := Finset.erase_subset _ _
  calc ‖∑ l ∈ (Icc (-(e : ℤ)) e).erase 0, b l‖ ^ 2
      ≤ (∑ l ∈ (Icc (-(e : ℤ)) e).erase 0, ‖b l‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (∑ l ∈ (Icc (-(e : ℤ)) e).erase 0, ((l.natAbs : ℝ))⁻¹) *
          ∑ l ∈ (Icc (-(e : ℤ)) e).erase 0, (l.natAbs : ℝ) * ‖b l‖ ^ 2 := by
        refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun l _ => by positivity)
          (fun l _ => by positivity) fun l hl => le_of_eq ?_
        have : (l.natAbs : ℝ) ≠ 0 := by
          exact_mod_cast Int.natAbs_ne_zero.mpr (Finset.ne_of_mem_erase hl)
        field_simp
    _ ≤ _ := mul_le_mul
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => by positivity)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => by positivity)
        (Finset.sum_nonneg fun l _ => by positivity) (Finset.sum_nonneg fun l _ => by positivity)

/-- `∑ᵢ ‖Yᵢ'‖² = ∑ₙ |a(n)|² (m - |supp n|) ≥ (m - e) ∑ₙ |a(n)|²`. -/
theorem sum_slice_ge {e : ℕ} {a : (Fin m → ℤ) → ℂ} (ha : ∀ n, a n ≠ 0 → l1 n ≤ e) :
    ((m : ℝ) - e) * ∑ n ∈ box m e, ‖a n‖ ^ 2 ≤ ∑ i, ∑ n ∈ slice e i, ‖a n‖ ^ 2 := by
  simp only [slice_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hn : a n = 0
  · simp [hn]
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => n i = 0)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (univ.filter fun i => ¬ n i = 0).card ≤ e := (suppCard_le_l1 n).trans (ha n hn)
    have h3 : (m : ℝ) ≤ (univ.filter fun i => n i = 0).card + e := by exact_mod_cast (by omega)
    linarith

/-- `∑ᵢ ‖Yᵢ''‖² ≤ 2 H_e ∑ₙ |n|₁ |a(n)|² ≤ 2 H_e e ∑ₙ |a(n)|²`. -/
theorem sum_slice_sub_le {e : ℕ} {a : (Fin m → ℤ) → ℂ} (ha : ∀ n, a n ≠ 0 → l1 n ≤ e) :
    ∑ i, ∑ n ∈ slice e i, ‖∑ l ∈ Icc (-(e : ℤ)) e, a (Function.update n i l) - a n‖ ^ 2 ≤
      2 * Taper.H e * e * ∑ n ∈ box m e, ‖a n‖ ^ 2 := by
  have hH : (0 : ℝ) ≤ 2 * Taper.H e := by
    rw [← sum_inv_natAbs]; exact Finset.sum_nonneg fun l _ => by positivity
  have h1 (i : Fin m) :
      ∑ n ∈ slice e i, ‖∑ l ∈ Icc (-(e : ℤ)) e, a (Function.update n i l) - a n‖ ^ 2 ≤
        2 * Taper.H e * ∑ n ∈ box m e, ((n i).natAbs : ℝ) * ‖a n‖ ^ 2 := by
    rw [sum_box_eq e i, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have h := norm_sq_sum_sub_le e fun l => a (Function.update n i l)
    have h0 : Function.update n i 0 = n := by
      rw [← (mem_slice.mp hn).1, Function.update_eq_self]
    simp only [h0] at h
    simpa only [Function.update_self] using h
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc (2 * (Taper.H e : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ hH
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  by_cases hn : a n = 0
  · simp [hn]
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha n hn) (sq_nonneg _)

/-- **Inequality (5.7)**: a square-minus-majorant test of cost at most `d` whose `A` has degree at
most `e` satisfies `√(m - e) ≤ √(2d + 1) + √(2 H_e e)`. -/
theorem IsSqm.sqrt_le {d e : ℕ} {r : Fin m → ℝ} {A : UnitAddTorus (Fin m) → ℂ}
    {Q : Fin m → UnitAddTorus (Fin m) → ℝ} (h : IsSqm d r A Q) (hr : ∀ i, 0 ≤ r i)
    (hA : A ∈ trigSpan m e) :
    √((m : ℝ) - e) ≤ √(2 * d + 1) + √(2 * Taper.H e * e) := by
  obtain ⟨a, ha, rfl⟩ := exists_charSum hA
  have h1 : ∑ n ∈ box m e, ‖a n‖ ^ 2 = 1 := by
    rw [← integral_norm_sq_charSum]; exact h.normalized
  have hU := h.sum_pin_le hr
  simp only [charSum_pin, integral_norm_sq_charSum] at hU
  have hL := sum_slice_ge ha
  have hV := sum_slice_sub_le ha
  rw [h1, mul_one] at hL hV
  have hM := sqrt_sum_le (univ.sigma fun i : Fin m => slice e i) (fun q => a q.2)
    fun q => ∑ l ∈ Icc (-(e : ℤ)) e, a (Function.update q.2 q.1 l)
  simp only [Finset.sum_sigma] at hM
  exact (Real.sqrt_le_sqrt hL).trans
    (hM.trans (add_le_add (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt hV)))

/-! ### The limit `m → ∞` -/

/-- The numerical contradiction at the end of Section 5.3: after division by `√m`, inequality (5.7)
with `d < (1 - ε) m / log m` would give `1 ≤ √(1 - ε)` in the limit. -/
theorem eventually_sqrt_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, √(2 / Real.log m + 1 / m) + √((1 - ε) * (1 + 1 / Real.log m)) <
      √(1 - 1 / Real.log m) := by
  have hm : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun m : ℕ => Real.log m) atTop atTop := Real.tendsto_log_atTop.comp hm
  have h1 : Tendsto (fun m : ℕ => 1 / Real.log m) atTop (𝓝 0) := hL.const_div_atTop 1
  have h2 : Tendsto (fun m : ℕ => 2 / Real.log m) atTop (𝓝 0) := hL.const_div_atTop 2
  have h3 : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := hm.const_div_atTop 1
  have hl : Tendsto (fun m : ℕ => √(2 / Real.log m + 1 / m) +
      √((1 - ε) * (1 + 1 / Real.log m))) atTop (𝓝 (√(0 + 0) + √((1 - ε) * (1 + 0)))) :=
    (h2.add h3).sqrt.add ((h1.const_add 1).const_mul (1 - ε)).sqrt
  have hr : Tendsto (fun m : ℕ => √(1 - 1 / Real.log m)) atTop (𝓝 √(1 - 0)) :=
    (h1.const_sub 1).sqrt
  refine hl.eventually_lt hr ?_
  rw [add_zero, Real.sqrt_zero, zero_add, add_zero, mul_one, sub_zero]
  exact Real.sqrt_lt_sqrt_iff_of_pos one_pos |>.mpr (by linarith)

/-- **Theorem 1.3 (ii)** as a statement about tests: for every `ε > 0` there is `m₁` such that for
`m ≥ m₁` and all radii `rᵢ ≥ 0`, every square-minus-majorant test has cost at least
`(1 - ε) m / log m`. -/
theorem isSqm_cost_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) →
      ∀ (d : ℕ) (A : UnitAddTorus (Fin m) → ℂ) (Q : Fin m → UnitAddTorus (Fin m) → ℝ),
        IsSqm d r A Q → (1 - ε) * (m / Real.log m) ≤ d := by
  have hm : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun m : ℕ => Real.log m) atTop atTop := Real.tendsto_log_atTop.comp hm
  obtain ⟨m₁, h₁⟩ := eventually_atTop.mp ((eventually_sqrt_lt hε).and (hL.eventually_ge_atTop 1))
  refine ⟨max m₁ 1, fun m hmm r hr d A Q h => ?_⟩
  obtain ⟨hlt, hL1⟩ := h₁ m ((le_max_left _ _).trans hmm)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hmm
  have hm0 : (0 : ℝ) < m := one_pos.trans_le hm1
  have hL0 : 0 < Real.log m := one_pos.trans_le hL1
  by_contra hd
  rw [not_le] at hd
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hX : 0 < (m : ℝ) / Real.log m := by positivity
  have hε1 : 0 < 1 - ε := by
    by_contra hneg
    nlinarith
  have hdX : (d : ℝ) ≤ m / Real.log m := by nlinarith
  obtain ⟨e, he, hA⟩ := h.trig_square
  have he0 : (0 : ℝ) ≤ e := e.cast_nonneg
  have heR : 2 * (e : ℝ) ≤ d := by exact_mod_cast he
  have hXm : (m : ℝ) / Real.log m ≤ m := div_le_self hm0.le hL1
  have hH : (Taper.H e : ℝ) ≤ 1 + Real.log m := by
    rw [Taper.H_eq_harmonic]
    refine (harmonic_le_one_add_log e).trans (add_le_add_right ?_ 1)
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · simpa using hL0.le
    · exact Real.log_le_log (by exact_mod_cast hpos) (by linarith)
  have b1 : (m : ℝ) * (1 - 1 / Real.log m) ≤ m - e := by
    have : (m : ℝ) * (1 - 1 / Real.log m) = m - m / Real.log m := by ring
    linarith
  have b2 : 2 * (d : ℝ) + 1 ≤ m * (2 / Real.log m + 1 / m) := by
    have : (m : ℝ) * (2 / Real.log m + 1 / m) = 2 * (m / Real.log m) + 1 := by field_simp
    linarith
  have b3 : 2 * (Taper.H e : ℝ) * e ≤ m * ((1 - ε) * (1 + 1 / Real.log m)) := by
    have e1 : (m : ℝ) * ((1 - ε) * (1 + 1 / Real.log m)) =
        (1 + Real.log m) * ((1 - ε) * (m / Real.log m)) := by field_simp; ring
    rw [e1]
    calc 2 * (Taper.H e : ℝ) * e = Taper.H e * (2 * e) := by ring
      _ ≤ (1 + Real.log m) * (2 * e) := mul_le_mul_of_nonneg_right hH (by positivity)
      _ ≤ (1 + Real.log m) * ((1 - ε) * (m / Real.log m)) :=
          mul_le_mul_of_nonneg_left (heR.trans hd.le) (by positivity)
  have key := (Real.sqrt_le_sqrt b1).trans ((h.sqrt_le hr hA).trans
    (add_le_add (Real.sqrt_le_sqrt b2) (Real.sqrt_le_sqrt b3)))
  rw [Real.sqrt_mul hm0.le, Real.sqrt_mul hm0.le, Real.sqrt_mul hm0.le, ← mul_add] at key
  exact absurd (le_of_mul_le_mul_left key (Real.sqrt_pos.mpr hm0)) (not_le.mpr hlt)

/-- A real number below every natural upper bound of `x` is below `x`. -/
theorem ereal_ge_of_nat {x : ℕ∞} {y : ℝ} (h : ∀ d : ℕ, x ≤ d → y ≤ d) :
    (y : EReal) ≤ ((x : ℝ≥0∞) : EReal) := by
  induction x using ENat.recTopCoe with
  | top => rw [ENat.toENNReal_top, EReal.coe_ennreal_top]; exact le_top
  | coe d =>
    rw [ENat.toENNReal_coe, ENNReal.toEReal_natCast, ← EReal.coe_natCast]
    exact EReal.coe_le_coe_iff.mpr (h d le_rfl)

/-- **Theorem 1.3 (ii)**: for every `ε > 0` there is `m₁` such that
`sqm(m, r) ≥ (1 - ε) m / log m` for every `m ≥ m₁` and all radii `rᵢ ≥ 0`, as an inequality between
extended reals. -/
theorem sqm_lower_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) →
      (((1 - ε) * (m / Real.log m) : ℝ) : EReal) ≤ ((sqm m r : ℝ≥0∞) : EReal) := by
  obtain ⟨m₁, h⟩ := isSqm_cost_ge hε
  refine ⟨m₁, fun m hm r hr => ereal_ge_of_nat fun d hd => ?_⟩
  obtain ⟨A, Q, hAQ⟩ := sqm_le_iff.mp hd
  exact h m hm r hr d A Q hAQ

/-- Theorem 1.3 (ii) at `r = 0`: `sqm(m, 0) ≥ (1 - ε) m / log m` for all large `m`. -/
theorem sqm_zero_lower_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
      (((1 - ε) * (m / Real.log m) : ℝ) : EReal) ≤ ((sqm m fun _ => 0 : ℝ≥0∞) : EReal) := by
  obtain ⟨m₁, h⟩ := sqm_lower_asymptotic hε
  exact ⟨m₁, fun m hm => h m hm _ fun _ => le_rfl⟩

end Paper1
