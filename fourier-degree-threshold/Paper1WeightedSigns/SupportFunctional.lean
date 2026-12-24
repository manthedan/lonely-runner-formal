module

public import Paper1WeightedSigns.Continuation
public import Paper1WeightedSigns.BetaIntegral
public import Paper1WeightedSigns.Torus
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# The support functional and its positivity (Section 2.2, Lemma 2.1, Proposition 4.7)

For a trigonometric polynomial `f` on `𝕋ᵏ`, with `m = k + 1`,

  `Λ_m(f) = ∑_n f̂(n) γ_{m, |supp n|}`,  `γ_{m,s} = (-1)^s / binom(m-1, s)`.

`supportFunctional_ge` is Proposition 4.7: if `f ≥ 0` has degree at most `d` and
`d (1 + log₂ J) ≤ δ m` with `δ = 5 · 10⁻¹⁸`, where `J` is the least power of two with `J ≥ d`,
then `Λ_m(f) ≥ (2/5) ∫ f`.

The estimates of the preceding files are for functions on the grid `{0, 1/N, …, (N-1)/N}ᵏ` with
`N = 8 J`; they are applied to the restriction of `f` to this grid.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open MeasureTheory UnitAddTorus Finset
open scoped Polynomial

/-! ### Fourier coefficients -/

variable {k d : ℕ}

/-- The Fourier coefficient `f̂(n) = ∫ f(x) e(-n · x) dx`. -/
def fcoeff (F : UnitAddTorus (Fin k) → ℂ) (n : Fin k → ℤ) : ℂ :=
  ∫ x, mFourier (-n) x * F x ∂haar k

/-- The Fourier coefficients of an explicit trigonometric sum; frequencies may be repeated. -/
theorem fcoeff_sum {κ : Type*} (T : Finset κ) (φ : κ → Fin k → ℤ) (c : κ → ℂ)
    {F : UnitAddTorus (Fin k) → ℂ} (hF : ∀ x, F x = ∑ l ∈ T, c l * mFourier (φ l) x)
    (n : Fin k → ℤ) : fcoeff F n = ∑ l ∈ T, if φ l = n then c l else 0 := by
  have h1 (x) : mFourier (-n) x * F x = ∑ l ∈ T, c l * mFourier (φ l - n) x := by
    rw [hF, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [sub_eq_neg_add, mFourier_add]; ring
  simp only [fcoeff, h1]
  rw [integral_finsetSum _ fun l _ =>
    (((mFourier (φ l - n)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _)]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_char_haar]
  simp only [sub_eq_zero, mul_ite, mul_one, mul_zero]

theorem tsum_fcoeff_mul {κ : Type*} (T : Finset κ) (φ : κ → Fin k → ℤ) (c : κ → ℂ)
    {F : UnitAddTorus (Fin k) → ℂ} (hF : ∀ x, F x = ∑ l ∈ T, c l * mFourier (φ l) x)
    (g : (Fin k → ℤ) → ℂ) : ∑' n, fcoeff F n * g n = ∑ l ∈ T, c l * g (φ l) := by
  classical
  rw [tsum_eq_sum (s := T.image φ) fun n hn => ?_]
  · simp only [fcoeff_sum T φ c hF, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l hl => ?_
    rw [sum_ite_eq, ite_eq_left (mem_image_of_mem φ hl)]
  · rw [fcoeff_sum T φ c hF, sum_eq_zero fun l hl => ?_, zero_mul]
    refine ite_eq_right fun h => hn ?_
    rw [← h]
    exact mem_image_of_mem φ hl

/-- A trigonometric polynomial is a finite sum of characters, with one coefficient for each
frequency. The frequency `0` is included for convenience. -/
theorem exists_expansion {F : UnitAddTorus (Fin k) → ℂ} (h : F ∈ trigSpan k d) :
    ∃ (T : Finset (Fin k → ℤ)) (c : (Fin k → ℤ) → ℂ), 0 ∈ T ∧ (∀ n ∈ T, l1 n ≤ d) ∧
      ∀ x, F x = ∑ n ∈ T, c n * mFourier n x := by
  classical
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp h
  refine ⟨insert 0 l.support, l, mem_insert_self _ _, fun n hn => ?_, fun x => ?_⟩
  · rcases mem_insert.mp hn with rfl | hn
    · simp [l1]
    · exact hl hn
  · rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset l (subset_insert 0 _) _
      (by simp), Finset.sum_apply]
    rfl

theorem integral_expansion {T : Finset (Fin k → ℤ)} {c : (Fin k → ℤ) → ℂ} (h0 : 0 ∈ T)
    {f : UnitAddTorus (Fin k) → ℝ} (hf : ∀ x, (f x : ℂ) = ∑ n ∈ T, c n * mFourier n x) :
    ∫ x, f x ∂haar k = (c 0).re := by
  have h1 := fcoeff_sum T id c hf 0
  simp only [fcoeff, neg_zero, mFourier_zero, one_apply, one_mul, id_eq] at h1
  rw [integral_complex_ofReal, sum_ite_eq', ite_eq_left h0] at h1
  rw [← h1, Complex.ofReal_re]

/-! ### The support functional -/

/-- (2.2): `γ_{m,s} = (-1)^s / binom(m-1, s)`. -/
def gam (m s : ℕ) : ℝ := (-1) ^ s / (m - 1).choose s

/-- (2.3): the support functional `Λ_m(f) = ∑_n f̂(n) γ_{m, |supp n|}` for `f` on `𝕋^(m-1)`; here
`k = m - 1`. The sum is real for real `f`, see `supportFunctional_im`. -/
def supportFunctional (f : UnitAddTorus (Fin k) → ℝ) : ℝ :=
  (∑' n, fcoeff (fun x => (f x : ℂ)) n * (gam (k + 1) (suppCard n) : ℂ)).re

theorem supportFunctional_eq {κ : Type*} (T : Finset κ) (φ : κ → Fin k → ℤ) (c : κ → ℂ)
    {f : UnitAddTorus (Fin k) → ℝ} (hf : ∀ x, (f x : ℂ) = ∑ l ∈ T, c l * mFourier (φ l) x) :
    supportFunctional f = ∑ l ∈ T, (c l).re * gam (k + 1) (suppCard (φ l)) := by
  rw [supportFunctional, tsum_fcoeff_mul T φ c hf, Complex.re_sum]
  exact sum_congr rfl fun l _ => Complex.re_mul_ofReal _ _

/-- `Λ_m(f)` is real for real `f`. -/
theorem supportFunctional_im (f : UnitAddTorus (Fin k) → ℝ) :
    (∑' n, fcoeff (fun x => (f x : ℂ)) n * (gam (k + 1) (suppCard n) : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, Complex.conj_tsum, ← (Equiv.neg (Fin k → ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  have h1 : suppCard (-n) = suppCard n := by simp [suppCard]
  simp only [Equiv.neg_apply, map_mul, Complex.conj_ofReal, h1]
  congr 1
  rw [fcoeff, fcoeff, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_ofReal]
  rw [← mFourier_neg, neg_neg]

/-- (2.4): the averaging identity `(m - s) γ_s + s γ_{s-1} = 0` for `1 ≤ s ≤ m - 1`. -/
theorem gam_averaging {m s : ℕ} (hs : 1 ≤ s) (hsm : s < m) :
    ((m : ℝ) - s) * gam m s + s * gam m (s - 1) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, s = i + 1 := ⟨s - 1, by omega⟩
  have h1 : (j.choose (i + 1) : ℝ) * (i + 1 : ℕ) = j.choose i * (j - i : ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq j i
  have h2 : (j.choose (i + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h3 : (j.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [Nat.cast_sub (by omega)] at h1
  simp only [gam, Nat.add_sub_cancel]
  push_cast at h1 ⊢
  field_simp
  rw [pow_succ]
  linear_combination (-1) ^ i * h1

/-- **Lemma 2.1**: `γ_s = m ∫₀^∞ (-t)^s (1+t)^{-m-1} dt` for `s ≤ m - 1`. -/
theorem gam_eq_integral {m s : ℕ} (h : s < m) :
    gam m s = m * ∫ t in Set.Ioi (0 : ℝ), (-t) ^ s * ((1 + t) ^ (m + 1))⁻¹ := by
  have h1 (t : ℝ) : (-t) ^ s * ((1 + t) ^ (m + 1))⁻¹ =
      (-1) ^ s * (t ^ s * ((1 + t) ^ (m + 1))⁻¹) := by rw [neg_pow]; ring
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp only [h1]
  rw [integral_const_mul, integral_beta s h, gam]
  field_simp

/-- **Lemma 2.1**, second assertion: `Λ_m(f) = m ∫₀^∞ Ψ_f(t) (1+t)^{-m-1} dt`. -/
theorem sum_gam_eq_integral {T : Finset (Fin k → ℤ)} (c : (Fin k → ℤ) → ℂ)
    (hT : ∀ n ∈ T, suppCard n < k + 1) :
    ∑ n ∈ T, (c n).re * gam (k + 1) (suppCard n) =
      (k + 1 : ℕ) * ∫ t in Set.Ioi (0 : ℝ), (psiPoly T c).eval t * ((1 + t) ^ (k + 1 + 1))⁻¹ := by
  have h1 (t : ℝ) : (psiPoly T c).eval t * ((1 + t) ^ (k + 1 + 1))⁻¹ =
      ∑ n ∈ T, (c n).re * ((-t) ^ suppCard n * ((1 + t) ^ (k + 1 + 1))⁻¹) := by
    rw [eval_psiPoly, sum_mul]
    exact sum_congr rfl fun n _ => by ring
  simp only [h1]
  rw [integral_finsetSum, mul_sum]
  · refine sum_congr rfl fun n hn => ?_
    rw [integral_const_mul, gam_eq_integral (hT n hn)]
    ring
  · intro n hn
    refine Integrable.const_mul ?_ _
    have h2 (t : ℝ) : (-t) ^ suppCard n * ((1 + t) ^ (k + 1 + 1))⁻¹ =
        (-1) ^ suppCard n * (t ^ suppCard n * ((1 + t) ^ (k + 1 + 1))⁻¹) := by
      rw [neg_pow]; ring
    simp only [h2]
    exact (integrableOn_beta (hT n hn)).const_mul _

/-! ### Restriction to a grid -/

/-- The grid point `u / N` of `𝕋ᵏ`. -/
def gridPt (N : ℕ) (u : Fin k → Fin N) : UnitAddTorus (Fin k) :=
  fun i => (((u i : ℕ) / N : ℝ) : AddCircle (1 : ℝ))

theorem mFourier_gridPt {N : ℕ} (n : Fin k → ℤ) (u : Fin k → Fin N) :
    mFourier n (gridPt N u) = ∏ i, ec (n i * ((u i : ℕ) / N : ℝ)) := by
  change ∏ i, AddCircle.fourier (n i) (gridPt N u i) = _
  refine prod_congr rfl fun i _ => ?_
  rw [gridPt, AddCircle.fourier_coe_apply, ec]
  congr 1
  push_cast
  ring

theorem gridTrig_of_expansion {N : ℕ} {T : Finset (Fin k → ℤ)} {c : (Fin k → ℤ) → ℂ}
    (hT : ∀ n ∈ T, l1 n ≤ d) {f : UnitAddTorus (Fin k) → ℝ}
    (hf : ∀ x, (f x : ℂ) = ∑ n ∈ T, c n * mFourier n x) :
    GridTrig d T c fun u : Fin k → Fin N => f (gridPt N u) where
  degree := hT
  expansion u := by simp only [hf, mFourier_gridPt]

theorem suppCard_eq_zero {n : Fin k → ℤ} : suppCard n = 0 ↔ n = 0 := by
  simp [suppCard, filter_eq_empty_iff, funext_iff]

theorem eval_zero_psiPoly {T : Finset (Fin k → ℤ)} (c : (Fin k → ℤ) → ℂ) (h0 : 0 ∈ T) :
    (psiPoly T c).eval 0 = (c 0).re := by
  rw [eval_psiPoly, sum_eq_single_of_mem 0 h0 fun n _ hn => ?_]
  · simp [suppCard]
  · rw [neg_zero, zero_pow (suppCard_eq_zero.not.mpr hn), mul_zero]

/-- **Proposition 4.7** (quantitative positivity) with `δ = 5 · 10⁻¹⁸`. Here `m = k + 1`, and
`Nat.clog 2 d + 1` is `L = 1 + log₂ J` for the least power of two `J ≥ d`. -/
theorem supportFunctional_ge (hd : 1 ≤ d)
    (hdL : (d : ℝ) * (Nat.clog 2 d + 1) ≤ 5 / 10 ^ 18 * (k + 1)) {f : UnitAddTorus (Fin k) → ℝ}
    (hf : IsTrigPoly d f) (hnn : ∀ x, 0 ≤ f x) :
    2 / 5 * ∫ x, f x ∂haar k ≤ supportFunctional f := by
  obtain ⟨T, c, h0, hT, hexp⟩ := exists_expansion hf
  set a := Nat.clog 2 d with ha
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdm : (d : ℝ) ≤ 5 / 10 ^ 18 * (k + 1) := by
    refine le_trans ?_ hdL
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith
  have hda : d ≤ 2 ^ a := Nat.le_pow_clog one_lt_two d
  have had : 2 ^ a ≤ 2 * d := by
    rcases hd.eq_or_lt with h1 | h1
    · rw [ha, ← h1]; simp
    · have h2 := Nat.pow_pred_clog_lt_self 2 h1
      have h3 : 0 < a := Nat.clog_pos one_lt_two h1
      rw [← ha] at h2
      obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [hb, Nat.pred_eq_sub_one, Nat.add_sub_cancel] at h2
      rw [hb, pow_succ]; omega
  have hG := gridTrig_of_expansion (N := 8 * 2 ^ a) hT hexp
  have hm0 : (0 : ℝ) < k + 1 := by positivity
  have hcard : (Fintype.card (Fin k) : ℝ) ≤ k + 1 := by rw [Fintype.card_fin]; linarith
  have hdLm : (d : ℝ) * (a + 1) ≤ k + 1 := by
    refine hdL.trans ?_
    linarith
  have hκ : 44316202 * √((k + 1 : ℝ) * (d * (a + 1))) ≤ (k + 1) / 8 := by
    have h1 : √((k + 1 : ℝ) * (d * (a + 1))) ≤ (k + 1) / (8 * 44316202) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc (k + 1 : ℝ) * (d * (a + 1)) ≤ (k + 1) * (5 / 10 ^ 18 * (k + 1)) := by gcongr
        _ = 5 / 10 ^ 18 * (k + 1) ^ 2 := by ring
        _ ≤ (1 / (8 * 44316202)) ^ 2 * (k + 1) ^ 2 := by gcongr; norm_num
        _ = _ := by ring
    calc _ ≤ 44316202 * ((k + 1 : ℝ) / (8 * 44316202)) := by gcongr
      _ = _ := by ring
  have hM : 0 ≤ (psiPoly T c).eval 0 := by
    rw [eval_zero_psiPoly c h0, ← integral_expansion h0 hexp]
    exact integral_nonneg hnn
  have hnat : 256 * d ≤ k + 1 := by
    have : (256 : ℝ) * d ≤ k + 1 := by linarith
    exact_mod_cast this
  have hup (t : ℝ) (ht : 0 ≤ t) : |(psiPoly T c).eval t| ≤
      (psiPoly T c).eval 0 * Real.exp ((k + 1 : ℕ) * t / 8) := by
    refine (abs_psi_le hG (fun u => hnn _) le_rfl had hda hcard hdLm ht).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
    push_cast
    calc _ ≤ (k + 1 : ℝ) / 8 * t := by gcongr
      _ = _ := by ring
  have key := two_fifths_le (natDegree_psiPoly_le hG) hd hnat hup (fun t ht ht' => ?_)
    fun t ht => ?_
  · rw [integral_expansion h0 hexp, ← eval_zero_psiPoly c h0,
      supportFunctional_eq T id c hexp]
    refine key.trans (sum_gam_eq_integral c fun n hn => ?_).ge
    have : suppCard n ≤ k := (card_filter_le _ _).trans (by simp)
    omega
  · refine le_trans ?_ (le_psi hG (fun u => hnn _) le_rfl had hda hcard hdLm ht ?_)
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hM
      push_cast
      calc _ ≤ (k + 1 : ℝ) / 8 * t := by gcongr
        _ = _ := by ring
    · push_cast at ht'
      have h1 : (2 : ℝ) ^ a ≤ 2 * d := by exact_mod_cast had
      calc (2 : ℝ) ^ a * t ≤ 2 * (5 / 10 ^ 18 * (k + 1)) * (32 / (k + 1)) := by
            gcongr
            linarith
        _ = 320 / 10 ^ 18 := by field_simp; norm_num
        _ ≤ 1 / 100 := by norm_num
  · refine abs_eval_le_pow (natDegree_psiPoly_le hG) (fun y hy => ?_) ht
    refine (hup y hy.1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
    have : ((k + 1 : ℕ) : ℝ) * y ≤ (k + 1 : ℕ) := mul_le_of_le_one_right (Nat.cast_nonneg _) hy.2
    linarith

end Paper1Signs
