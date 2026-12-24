module

public import Paper1WeightedSigns.SupportFunctional
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The unrestricted lower bound: Theorem 1.1 (i) and (iii)

* `integral_nonpos_of_positivity`: Proposition 2.2, (a) ⇒ (c). If `Λ_m ≥ 0` on nonnegative
  polynomials of degree at most `d ≤ m - 1` on `𝕋^(m-1)`, then a polynomial of degree at most `d`
  on `𝕋ᵐ` that is nonpositive on the hyperplanes `xᵢ = 0` has nonpositive mean.
* `exists_cubature`: Proposition 2.2, (c) ⇒ (b), by strict separation in finite dimension.
* `measure_of_cubature`: the measure in (b) that belongs to a finite cubature formula.
* `dStar_lower_bound`: **Theorem 1.1 (i)** with `c₀ = 10⁻¹⁸`, for all `m ≥ 2` and all radii.
* `hyperplane_cubature`: **Theorem 1.1 (iii)** with the same constant.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open MeasureTheory UnitAddTorus Finset
open scoped ENNReal

variable {k d : ℕ}

/-! ### Slices -/

theorem mFourier_insertNth (i : Fin (k + 1)) (n : Fin (k + 1) → ℤ) (y : UnitAddTorus (Fin k)) :
    mFourier n (i.insertNth (0 : AddCircle (1 : ℝ)) y : UnitAddTorus (Fin (k + 1))) =
      mFourier (i.removeNth n) y := by
  change ∏ j, AddCircle.fourier (n j) _ = ∏ j, AddCircle.fourier (i.removeNth n j) (y j)
  rw [Fin.prod_univ_succAbove _ i]
  simp [Fin.removeNth]

theorem l1_removeNth_le (i : Fin (k + 1)) (n : Fin (k + 1) → ℤ) : l1 (i.removeNth n) ≤ l1 n := by
  rw [l1, l1, Fin.sum_univ_succAbove _ i]
  exact Nat.le_add_left _ _

/-- The averaging identity summed over the position of the inserted zero. -/
theorem sum_gam_removeNth {n : Fin (k + 1) → ℤ} (hn : suppCard n < k + 1) :
    ∑ i : Fin (k + 1), gam (k + 1) (suppCard (i.removeNth n)) =
      if n = 0 then ((k + 1 : ℕ) : ℝ) else 0 := by
  have h1 (i : Fin (k + 1)) : gam (k + 1) (suppCard (i.removeNth n)) =
      if n i ≠ 0 then gam (k + 1) (suppCard n - 1) else gam (k + 1) (suppCard n) := by
    have := suppCard_removeNth i n
    split_ifs with h
    · rw [ite_eq_left h] at this
      congr 1; omega
    · rw [ite_eq_right h] at this
      congr 1; omega
  have h2 : ((univ.filter fun i => ¬ n i ≠ 0).card : ℝ) = ((k + 1 : ℕ) : ℝ) - suppCard n := by
    have := card_filter_add_card_filter_not (s := univ) fun i : Fin (k + 1) => n i ≠ 0
    rw [card_univ, Fintype.card_fin] at this
    have h3 : (suppCard n : ℝ) + ((univ.filter fun i => ¬ n i ≠ 0).card : ℝ) = (k + 1 : ℕ) := by
      exact_mod_cast this
    linarith
  simp only [h1]
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, h2]
  split_ifs with h
  · rw [suppCard_eq_zero.mpr h]
    simp [h, gam]
  · have h3 := gam_averaging (m := k + 1)
      (Nat.one_le_iff_ne_zero.mpr (suppCard_eq_zero.not.mpr h)) hn
    rw [add_comm]
    exact h3

/-- **Proposition 2.2, (a) ⇒ (c)**, with `m = k + 1`. -/
theorem integral_nonpos_of_positivity (hdk : d ≤ k)
    (hΛ : ∀ f : UnitAddTorus (Fin k) → ℝ, IsTrigPoly d f → (∀ x, 0 ≤ f x) →
      0 ≤ supportFunctional f)
    {P : UnitAddTorus (Fin (k + 1)) → ℝ} (hP : IsTrigPoly d P)
    (hneg : ∀ x, (∃ i, x i = 0) → P x ≤ 0) : ∫ x, P x ∂haar (k + 1) ≤ 0 := by
  obtain ⟨T, c, h0, hT, hexp⟩ := exists_expansion hP
  let f : Fin (k + 1) → UnitAddTorus (Fin k) → ℝ := fun i y =>
    -P (i.insertNth (0 : AddCircle (1 : ℝ)) y : UnitAddTorus (Fin (k + 1)))
  have hf (i) (y) : (f i y : ℂ) = ∑ n ∈ T, -c n * mFourier (i.removeNth n) y := by
    simp only [f, Complex.ofReal_neg, hexp, mFourier_insertNth, neg_mul, sum_neg_distrib]
  have hdeg (i) : IsTrigPoly d (f i) := by
    have h1 : (fun y => (f i y : ℂ)) =
        ∑ n ∈ T, (-c n) • (⇑(mFourier (i.removeNth n)) : UnitAddTorus (Fin k) → ℂ) := by
      funext y
      rw [hf, Finset.sum_apply]
      rfl
    rw [IsTrigPoly, h1]
    exact Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ <| Submodule.subset_span
      ⟨_, (l1_removeNth_le i n).trans (hT n hn), rfl⟩
  have hpos (i) : 0 ≤ supportFunctional (f i) := hΛ _ (hdeg i) fun y =>
    neg_nonneg.mpr (hneg _ ⟨i, Fin.insertNth_apply_same _ _ _⟩)
  have hsum : ∑ i, supportFunctional (f i) = -((k + 1 : ℕ) * (c 0).re) := by
    simp only [supportFunctional_eq T _ _ (hf _)]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [sum_eq_single_of_mem 0 h0 fun n hn hne => ?_]
    · rw [sum_gam_removeNth (by simp [suppCard]), ite_eq_left rfl, Complex.neg_re]
      ring
    · rw [sum_gam_removeNth ((suppCard_le n).trans_lt ((hT n hn).trans_lt (by omega))),
        ite_eq_right hne, mul_zero]
  have h1 : 0 ≤ -(((k + 1 : ℕ) : ℝ) * (c 0).re) := hsum ▸ sum_nonneg fun i _ => hpos i
  rw [integral_expansion h0 hexp]
  have h2 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  by_contra h
  nlinarith [mul_pos h2 (not_le.mp h)]

/-! ### Tests and `d*` -/

/-- No test of degree at most `d` exists if and only if `d* > d`. -/
theorem succ_le_dStar_iff {m : ℕ} {r : Fin m → ℝ} : ((d + 1 : ℕ) : ℕ∞) ≤ dStar m r ↔
    ¬ ∃ P : UnitAddTorus (Fin m) → ℝ, IsTrigPoly d P ∧ IsTest r P := by
  constructor
  · rintro h hP
    have h1 : dStar m r ≤ d := iInf₂_le d hP
    have : d + 1 ≤ d := by exact_mod_cast h.trans h1
    omega
  · intro h
    refine le_iInf₂ fun e ⟨P, hP, ht⟩ => ?_
    by_contra hlt
    have hed : e < d + 1 := by exact_mod_cast not_le.mp hlt
    exact h ⟨P, trigSpan_mono (by omega) hP, ht⟩

/-- A constant is not a test. -/
theorem one_le_dStar {m : ℕ} (hm : 1 ≤ m) {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i) :
    ((0 + 1 : ℕ) : ℕ∞) ≤ dStar m r := by
  refine succ_le_dStar_iff.mpr fun ⟨P, hP, ht⟩ => ?_
  obtain ⟨T, c, h0, hT, hexp⟩ := exists_expansion hP
  have hz (n) (hn : n ∈ T) : n = 0 := by
    have h1 := Nat.le_zero.mp (hT n hn)
    funext i
    exact Int.natAbs_eq_zero.mp (sum_eq_zero_iff.mp h1 i (mem_univ i))
  have h2 (x) : P x = (c 0).re := by
    have h3 := hexp x
    rw [sum_eq_single_of_mem 0 h0 fun n hn hne => absurd (hz n hn) hne] at h3
    simp only [mFourier_zero, one_apply, mul_one] at h3
    rw [← h3, Complex.ofReal_re]
  have h3 := ht.nonpos 0 ⟨⟨0, hm⟩, by simpa using hr _⟩
  have h4 := ht.mean_pos
  rw [integral_expansion h0 hexp, ← h2 0] at h4
  linarith

/-! ### Arithmetic of the constant -/

/-- `c₀ = δ / 5 = 10⁻¹⁸`. -/
def c₀ : ℝ := 1 / 10 ^ 18

/-- `d ≤ c₀ m / log m` implies `d L ≤ δ m`. -/
theorem degree_mul_scales_le {m : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (h : (d : ℝ) ≤ c₀ * m / Real.log m) :
    d < m ∧ (d : ℝ) * (Nat.clog 2 d + 1) ≤ 5 / 10 ^ 18 * m := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hl := Real.log_two_gt_d9
  have hlm : Real.log 2 ≤ Real.log m := Real.log_le_log two_pos hm2
  have hlm0 : 0 < Real.log m := by linarith
  rw [le_div_iff₀ hlm0, c₀] at h
  have hdm : (d : ℝ) < m := by
    have : (d : ℝ) * (1 / 2) ≤ d * Real.log m := by gcongr; linarith
    linarith
  refine ⟨by exact_mod_cast hdm, ?_⟩
  set a := Nat.clog 2 d with ha
  have h1 : 2 ^ a ≤ 2 * d := by
    rcases hd.eq_or_lt with h1 | h1
    · rw [ha, ← h1]; simp
    · have h2 := Nat.pow_pred_clog_lt_self 2 h1
      have h3 : 0 < a := Nat.clog_pos one_lt_two h1
      rw [← ha] at h2
      obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [hb, Nat.pred_eq_sub_one, Nat.add_sub_cancel] at h2
      rw [hb, pow_succ]; omega
  have h2 : (a : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_pow, ← Real.log_mul two_ne_zero (by linarith)]
    refine Real.log_le_log (by positivity) ?_
    calc (2 : ℝ) ^ a ≤ 2 * d := by exact_mod_cast h1
      _ ≤ 2 * m := by linarith
  have h3 : (a : ℝ) + 1 ≤ 5 * Real.log m := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  calc (d : ℝ) * (a + 1) ≤ d * (5 * Real.log m) := by gcongr
    _ = 5 * (d * Real.log m) := by ring
    _ ≤ 5 * (1 / 10 ^ 18 * m) := by gcongr
    _ = _ := by ring

/-- `d* > d` for every `1 ≤ d ≤ c₀ m / log m`. -/
theorem succ_le_dStar {m : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) (h : (d : ℝ) ≤ c₀ * m / Real.log m)
    {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i) : ((d + 1 : ℕ) : ℕ∞) ≤ dStar m r := by
  obtain ⟨h1, h2⟩ := degree_mul_scales_le hm hd h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine succ_le_dStar_iff.mpr fun ⟨P, hP, ht⟩ => ?_
  refine absurd ht.mean_pos (not_lt.mpr (integral_nonpos_of_positivity (by omega)
    (fun f hf hnn => ?_) hP fun x ⟨i, hi⟩ => ht.nonpos x ⟨i, by simpa [hi] using hr i⟩))
  refine le_trans ?_ (supportFunctional_ge hd (by exact_mod_cast h2) hf hnn)
  have : 0 ≤ ∫ x, f x ∂haar k := integral_nonneg hnn
  positivity

/-- **Theorem 1.1 (i)**, integer form: `d*(m, r) ≥ ⌊c₀ m / log m⌋ + 1` for all `m ≥ 2` and all
radii `r ≥ 0`. -/
theorem dStar_lower_bound_floor {m : ℕ} (hm : 2 ≤ m) {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i) :
    ((⌊c₀ * m / Real.log m⌋₊ + 1 : ℕ) : ℕ∞) ≤ dStar m r := by
  rcases Nat.eq_zero_or_pos ⌊c₀ * m / Real.log m⌋₊ with h | h
  · rw [h]; exact one_le_dStar (by omega) hr
  · refine succ_le_dStar hm h (Nat.floor_le ?_) hr
    have : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    rw [c₀]; positivity

/-- **Theorem 1.1 (i)**: `d*(m, r) ≥ c₀ m / log m` with `c₀ = 10⁻¹⁸`, for all `m ≥ 2` and all radii
`r ≥ 0`. -/
theorem dStar_lower_bound {m : ℕ} (hm : 2 ≤ m) {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i) :
    ENNReal.ofReal (c₀ * m / Real.log m) ≤ (dStar m r : ℝ≥0∞) := by
  have h1 : ((⌊c₀ * m / Real.log m⌋₊ + 1 : ℕ) : ℝ≥0∞) ≤ (dStar m r : ℝ≥0∞) := by
    exact_mod_cast ENat.toENNReal_le.mpr (dStar_lower_bound_floor hm hr)
  refine le_trans ?_ h1
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  exact (Nat.lt_floor_add_one _).le

/-- **Theorem 1.1 (i)** for a single test: every test has degree larger than `c₀ m / log m`. -/
theorem degree_gt_of_isTest {m : ℕ} (hm : 2 ≤ m) {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i)
    {P : UnitAddTorus (Fin m) → ℝ} (hP : IsTrigPoly d P) (ht : IsTest r P) :
    c₀ * m / Real.log m < d := by
  have h1 : ((⌊c₀ * m / Real.log m⌋₊ + 1 : ℕ) : ℕ∞) ≤ d :=
    (dStar_lower_bound_floor hm hr).trans (iInf₂_le d ⟨P, hP, ht⟩)
  exact Nat.lt_of_floor_lt (by exact_mod_cast h1)

/-! ### Positive cubature on the hyperplanes -/

/-- In finite dimension the convex hull of a compact set is compact (by Carathéodory's theorem). -/
theorem isCompact_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  let D := Module.finrank ℝ E + 1
  let g : (Fin D → ℝ) × (Fin D → E) → E := fun p => ∑ i, p.1 i • p.2 i
  have hg : Continuous g := by fun_prop
  let S : Set (Fin D → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hS : IsCompact S := by
    refine (isCompact_univ_pi fun _ : Fin D =>
      isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ fun w hw i _ => ⟨hw.1 i, hw.2 ▸ single_le_sum (fun j _ => hw.1 j) (mem_univ i)⟩
    have : S = (⋂ i, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by ext; simp [S]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hK : IsCompact (S ×ˢ (Set.univ.pi fun _ : Fin D => s)) :=
    hS.prod (isCompact_univ_pi fun _ => hs)
  suffices convexHull ℝ s = g '' (S ×ˢ (Set.univ.pi fun _ : Fin D => s)) by
    rw [this]; exact hK.image hg
  refine Set.Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨ι, _, z, w, hz, hind, hw, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ Fintype.card (Fin D) := by
      rw [Fintype.card_fin]
      exact hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    obtain ⟨i0⟩ : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hw1
    refine ⟨(Function.extend e w 0, Function.extend e z fun _ => z i0), ⟨⟨fun j => ?_, ?_⟩, ?_⟩, ?_⟩
    · by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        simpa only [e.injective.extend_apply] using (hw i).le
      · simp only [Function.extend_apply' _ _ _ hj, Pi.zero_apply, le_refl]
    · rw [← hw1]
      refine (sum_of_injOn e e.injective.injOn (fun _ _ => mem_coe.mpr (mem_univ _))
        (fun j _ hj => ?_) fun i _ => ?_).symm
      · exact Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hj ⟨i, mem_coe.mpr (mem_univ _), hi⟩
      · simp only [e.injective.extend_apply]
    · intro j _
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        simp only [e.injective.extend_apply]
        exact hz ⟨i, rfl⟩
      · simp only [Function.extend_apply' _ _ _ hj]
        exact hz ⟨i0, rfl⟩
    · refine (sum_of_injOn e e.injective.injOn (fun _ _ => mem_coe.mpr (mem_univ _))
        (fun j _ hj => ?_) fun i _ => ?_).symm
      · have : Function.extend e w 0 j = 0 :=
          Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hj ⟨i, mem_coe.mpr (mem_univ _), hi⟩
        simp only [this, zero_smul]
      · simp only [e.injective.extend_apply]
  · rintro _ ⟨⟨w, z⟩, ⟨⟨hw, hw1⟩, hz⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw i) hw1 fun i _ =>
      subset_convexHull ℝ s (hz i (Set.mem_univ i))

/-- The frequencies `0 < |n|₁ ≤ d`. -/
abbrev Freq (m d : ℕ) : Type := {n : Fin m → ℤ // n ≠ 0 ∧ l1 n ≤ d}

theorem finite_freq (m d : ℕ) : Finite (Freq m d) := by
  refine Set.Finite.to_subtype (s := {n : Fin m → ℤ | n ≠ 0 ∧ l1 n ≤ d})
    ((Set.Finite.pi' fun _ : Fin m => Set.finite_Icc (-(d : ℤ)) d).subset ?_)
  rintro n ⟨-, hn⟩
  have h1 (i) : |n i| ≤ d := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (single_le_sum (f := fun i => (n i).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans hn
  exact fun i => abs_le.mp (h1 i)

/-- **Proposition 2.2, (c) ⇒ (b)**: if no test of degree at most `d` exists for `r = 0`, there are
finitely many points on the hyperplanes `xᵢ = 0` and positive weights of sum `1` for which all
characters of length `1, …, d` have mean zero. -/
theorem exists_cubature {m : ℕ} (h : ((d + 1 : ℕ) : ℕ∞) ≤ dStar m 0) :
    ∃ (N : ℕ) (x : Fin N → UnitAddTorus (Fin m)) (w : Fin N → ℝ), (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ (∀ i, ∃ j, x i j = 0) ∧
      ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∑ i, (w i : ℂ) * mFourier n (x i) = 0 := by
  classical
  have := finite_freq m d
  have := Fintype.ofFinite (Freq m d)
  let ev : UnitAddTorus (Fin m) → Freq m d → ℂ := fun x n => mFourier n.1 x
  have hev : Continuous ev := continuous_pi fun n => (mFourier n.1).continuous
  let Hyp : Set (UnitAddTorus (Fin m)) := {x | ∃ i, x i = 0}
  have hHyp : IsClosed Hyp := by
    have : Hyp = ⋃ i, {x | x i = 0} := by ext; simp [Hyp]
    rw [this]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  have hK : IsCompact (convexHull ℝ (ev '' Hyp)) :=
    isCompact_convexHull (hHyp.isCompact.image hev)
  have hmem : (0 : Freq m d → ℂ) ∈ convexHull ℝ (ev '' Hyp) := by
    by_contra h0
    obtain ⟨φ, u, hu0, hu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      hK.isClosed h0
    rw [map_zero] at hu0
    refine succ_le_dStar_iff.mp h ⟨fun x => u - φ (ev x), ?_, ?_, ?_⟩
    · -- a trigonometric polynomial of degree at most `d`
      let α : Freq m d → ℂ := fun n =>
        ((φ (Pi.single n 1) : ℂ) - Complex.I * φ (Pi.single n Complex.I)) / 2
      have h1 (x) : (φ (ev x) : ℂ) = ∑ n : Freq m d,
          (α n * mFourier n.1 x + starRingEnd ℂ (α n) * mFourier (-n.1) x) := by
        have h2 : ev x = ∑ n, ((ev x n).re • (Pi.single n 1 : Freq m d → ℂ) +
            (ev x n).im • (Pi.single n Complex.I : Freq m d → ℂ)) := by
          funext l
          rw [Finset.sum_apply, sum_eq_single_of_mem l (mem_univ l) fun n _ hn => by
            simp [Pi.single_eq_of_ne hn.symm]]
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Complex.real_smul, mul_one]
          exact (Complex.re_add_im _).symm
        rw [h2, map_sum, Complex.ofReal_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mFourier_neg]
        have h3 : mFourier n.1 x = ((ev x n).re : ℂ) + (ev x n).im * Complex.I :=
          (Complex.re_add_im _).symm
        rw [h3]
        simp only [α, map_div₀, map_sub, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
          Complex.ofReal_add, Complex.ofReal_mul, map_ofNat]
        linear_combination (((ev x n).im : ℂ) * φ (Pi.single n Complex.I)) * Complex.I_sq
      have h4 : (fun x => ((u - φ (ev x) : ℝ) : ℂ)) =
          (u : ℂ) • (⇑(mFourier (0 : Fin m → ℤ)) : UnitAddTorus (Fin m) → ℂ) -
            ∑ n : Freq m d, (α n • (⇑(mFourier n.1) : UnitAddTorus (Fin m) → ℂ) +
              starRingEnd ℂ (α n) • (⇑(mFourier (-n.1)) : UnitAddTorus (Fin m) → ℂ)) := by
        funext x
        have h5 : mFourier (0 : Fin m → ℤ) x = 1 := by rw [mFourier_zero]; rfl
        rw [Complex.ofReal_sub, h1, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, h5]
        simp
      rw [IsTrigPoly, h4]
      have h5 (n : Fin m → ℤ) (hn : l1 n ≤ d) :
          (⇑(mFourier n) : UnitAddTorus (Fin m) → ℂ) ∈ trigSpan m d :=
        Submodule.subset_span ⟨n, hn, rfl⟩
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (h5 0 (by simp [l1])))
        (Submodule.sum_mem _ fun n _ => Submodule.add_mem _
          (Submodule.smul_mem _ _ (h5 _ n.2.2)) (Submodule.smul_mem _ _ (h5 _ ?_)))
      simpa [l1] using n.2.2
    · -- the mean is `u`
      have hint : Integrable ev (haar m) :=
        hev.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h1 : ∫ x, ev x ∂haar m = 0 := by
        funext n
        have h2 := ContinuousLinearMap.integral_comp_comm
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Freq m d => ℂ) n) hint
        refine h2.symm.trans ?_
        change ∫ x, mFourier n.1 x ∂haar m = 0
        rw [integral_char_haar, ite_eq_right n.2.1]
      have h2 : ∫ x, φ (ev x) ∂haar m = 0 := by
        rw [ContinuousLinearMap.integral_comp_comm φ hint, h1, map_zero]
      rw [integral_sub (integrable_const _) (φ.integrable_comp hint), h2]
      simpa using hu0
    · rintro x ⟨i, hi⟩
      have hi0 : x i = 0 := norm_le_zero_iff.mp hi
      have := hu _ (subset_convexHull ℝ _ ⟨x, ⟨i, hi0⟩, rfl⟩)
      linarith
  obtain ⟨ι, _, z, w, hz, -, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  choose x hx hxz using fun i => hz ⟨i, rfl⟩
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, x ∘ e, w ∘ e, fun i => hw _, ?_, fun i => hx _, fun n hn hd => ?_⟩
  · rw [← hw1]; exact e.sum_comp w
  · have h1 := congrFun hsum ⟨n, hn, hd⟩
    rw [Finset.sum_apply] at h1
    rw [← h1.trans (Pi.zero_apply _), ← e.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, ← hxz, Complex.real_smul]
    rfl

/-- **Theorem 1.1 (iii)**, with a finitely supported measure: for `m ≥ 2` and
`1 ≤ d ≤ c₀ m / log m` there is a positive cubature formula of degree `d` for the Haar measure of
`𝕋ᵐ` with all nodes on the hyperplanes `xᵢ = 0`. -/
theorem hyperplane_cubature_finite {m : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (h : (d : ℝ) ≤ c₀ * m / Real.log m) :
    ∃ (N : ℕ) (x : Fin N → UnitAddTorus (Fin m)) (w : Fin N → ℝ), (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ (∀ i, ∃ j, x i j = 0) ∧
      ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∑ i, (w i : ℂ) * mFourier n (x i) = 0 :=
  exists_cubature (succ_le_dStar hm hd h fun _ => le_rfl)

/-- The probability measure `∑ᵢ wᵢ δ_{xᵢ}` of a positive cubature formula on the hyperplanes. -/
theorem measure_of_cubature {m N : ℕ} {x : Fin N → UnitAddTorus (Fin m)} {w : Fin N → ℝ}
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hx : ∀ i, ∃ j, x i j = 0)
    (hn : ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∑ i, (w i : ℂ) * mFourier n (x i) = 0) :
    ∃ μ : Measure (UnitAddTorus (Fin m)), IsProbabilityMeasure μ ∧ μ {x | ∃ i, x i = 0} = 1 ∧
      ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂μ = 0 := by
  let μ : Measure (UnitAddTorus (Fin m)) := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)
  have h1 : ∑ i, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (hw i).le, hw1, ENNReal.ofReal_one]
  refine ⟨μ, ⟨?_⟩, ?_, fun n hn0 hl => ?_⟩
  · simp [μ, h1]
  · have h2 (i) : Measure.dirac (x i) {x : UnitAddTorus (Fin m) | ∃ i, x i = 0} = 1 :=
      Measure.dirac_apply_of_mem (hx i)
    simp [μ, h2, h1]
  · have hint (i) : Integrable (fun y => mFourier n y)
        (ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
      ((mFourier n).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_finsetSum_measure fun i _ => hint i, ← hn n hn0 hl]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i).le, Complex.real_smul]

/-- **Theorem 1.1 (iii)**: for `m ≥ 2` and `1 ≤ d ≤ c₀ m / log m` there is a Borel probability
measure on `𝕋ᵐ`, carried by the hyperplanes `xᵢ = 0`, all of whose Fourier coefficients of length
`1, …, d` vanish. -/
theorem hyperplane_cubature {m : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (h : (d : ℝ) ≤ c₀ * m / Real.log m) :
    ∃ μ : Measure (UnitAddTorus (Fin m)), IsProbabilityMeasure μ ∧ μ {x | ∃ i, x i = 0} = 1 ∧
      ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂μ = 0 := by
  obtain ⟨N, x, w, hw, hw1, hx, hn⟩ := hyperplane_cubature_finite hm hd h
  exact measure_of_cubature hw hw1 hx hn

end Paper1Signs
