module

public import Paper1FourierCertificates.ExtraSlab
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Lemma 5.11 (ii): the mass of the taper near an additional slab

The taper is compared with `T♭ = T_{S,B} ∏_{i ∈ K} ω̃(xᵢ)`, where `K` is the set of coordinates of
Lemma 5.8 and `S` is its complement. The symbol satisfies `0 ≤ ω̃ ≤ 1 + 2 / H_D`, which is (5.12), and
`T - T♭` is small in mean square because `K` is small. -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus Finset

namespace Taper

variable {m : ℕ}

/-! ### The symbol of the taper -/

/-- `2 sin(πs) ∑_{J < j ≤ n} cos(2πjs) = sin((2n+1)πs) - sin((2J+1)πs)`. -/
theorem sin_mul_sum_cos (s : ℝ) {J n : ℕ} (h : J ≤ n) :
    2 * Real.sin (Real.pi * s) * ∑ j ∈ Icc (J + 1) n, Real.cos (2 * Real.pi * j * s) =
      Real.sin ((2 * n + 1) * (Real.pi * s)) - Real.sin ((2 * J + 1) * (Real.pi * s)) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    have h1 := Real.sin_sub_sin ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (Real.pi * s))
      ((2 * n + 1) * (Real.pi * s))
    have e1 : ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (Real.pi * s) - (2 * n + 1) * (Real.pi * s)) / 2 =
        Real.pi * s := by push_cast; ring
    have e2 : ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (Real.pi * s) + (2 * n + 1) * (Real.pi * s)) / 2 =
        2 * Real.pi * ((n + 1 : ℕ) : ℝ) * s := by push_cast; ring
    rw [e1, e2] at h1
    linarith

/-- `∑_{j ≤ n} cos(2πjs) / j ≥ -2`, by partial summation beyond `1 / (4s)`. -/
theorem sum_cos_div_ge {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) (n : ℕ) :
    -2 ≤ ∑ j ∈ Icc 1 n, Real.cos (2 * Real.pi * j * s) / j := by
  have hpi := Real.pi_pos
  set J := ⌊1 / (4 * s)⌋₊ with hJ
  have hJ1 : (J : ℝ) ≤ 1 / (4 * s) := Nat.floor_le (by positivity)
  have hJ2 : 1 / (4 * s) < J + 1 := Nat.lt_floor_add_one _
  have hpos (n : ℕ) (hn : n ≤ J) : 0 ≤ ∑ j ∈ Icc 1 n, Real.cos (2 * Real.pi * j * s) / j := by
    refine Finset.sum_nonneg fun j hj => div_nonneg ?_ j.cast_nonneg
    have h1 : (j : ℝ) ≤ 1 / (4 * s) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hj).2.trans hn) hJ1
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ 2 * Real.pi * j * s := by positivity
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by nlinarith)
  rcases le_total n J with hn | hn
  · linarith [hpos n hn]
  set C : ℕ → ℝ := fun n => ∑ j ∈ Icc (J + 1) n, Real.cos (2 * Real.pi * j * s) with hC
  have hCb (n : ℕ) (hn : J ≤ n) : |C n| ≤ 1 / (2 * s) := by
    have h1 := sin_mul_sum_cos s hn
    have h2 : 2 / Real.pi * (Real.pi * s) ≤ Real.sin (Real.pi * s) :=
      Real.mul_le_sin (by positivity) (by nlinarith)
    have h3 : 2 / Real.pi * (Real.pi * s) = 2 * s := by field_simp
    rw [h3] at h2
    have h4 : |2 * Real.sin (Real.pi * s) * C n| ≤ 2 := by
      simp only [hC]
      rw [h1, abs_le]
      constructor <;>
        linarith [Real.sin_le_one ((2 * n + 1) * (Real.pi * s)),
          Real.neg_one_le_sin ((2 * n + 1) * (Real.pi * s)),
          Real.sin_le_one ((2 * J + 1) * (Real.pi * s)),
          Real.neg_one_le_sin ((2 * J + 1) * (Real.pi * s))]
    rw [abs_mul, abs_of_pos (by linarith)] at h4
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg (C n)]
  have key : -(1 / (2 * s)) * (1 / (J + 1) - 1 / (n + 1)) ≤
      ∑ j ∈ Icc 1 n, Real.cos (2 * Real.pi * j * s) / j - C n / (n + 1) := by
    induction n, hn using Nat.le_induction with
    | base => simpa [hC] using hpos J le_rfl
    | succ n hn ih =>
      have h1 : C (n + 1) = C n + Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * s) := by
        simp only [hC]
        rw [Finset.sum_Icc_succ_top (by omega)]
      have h2 := (abs_le.mp (hCb (n + 1) (by omega))).1
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hn0 : (0 : ℝ) < n + 1 := by positivity
      have hn1 : (0 : ℝ) < n + 1 + 1 := by positivity
      have h3 : 0 ≤ 1 / ((n : ℝ) + 1) - 1 / (n + 1 + 1) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hn0 (by linarith))
      have h4 := mul_le_mul_of_nonneg_right h2 h3
      have e : Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * s) / ((n + 1 : ℕ) : ℝ) -
          C (n + 1) / (((n + 1 : ℕ) : ℝ) + 1) + C n / (n + 1) =
            C (n + 1) * (1 / ((n : ℝ) + 1) - 1 / (n + 1 + 1)) := by
        rw [h1]; push_cast; field_simp; ring
      push_cast at e ⊢
      linarith
  have h1 := (abs_le.mp (hCb n hn)).1
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / (n + 1))
  have h3 : 1 / (2 * s) * (1 / ((J : ℝ) + 1)) ≤ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hJ2
    rw [← one_div_mul_one_div_rev, mul_assoc, ← mul_assoc]
    rw [show 1 / s * (1 / 2) * (1 / ((J : ℝ) + 1)) = 1 / (2 * s * (J + 1)) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : C n * (1 / ((n : ℝ) + 1)) = C n / (n + 1) := by ring
  rw [h4] at h2
  linarith

/-- The symbol `ω̃(x) = ∑_ℓ ω_ℓ e(ℓx)`. -/
def symb (D : ℕ) (x : UnitAddCircle) : ℝ := ∑ l ∈ Icc (-(D : ℤ)) D, omega D l * cs l x

theorem symb_ofReal (D : ℕ) (x : UnitAddCircle) :
    (symb D x : ℂ) = ∑ l ∈ Icc (-(D : ℤ)) D, (omega D l : ℂ) * AddCircle.fourier l x := by
  have h : (starRingEnd ℂ) (∑ l ∈ Icc (-(D : ℤ)) D, (omega D l : ℂ) * AddCircle.fourier l x) =
      ∑ l ∈ Icc (-(D : ℤ)) D, (omega D l : ℂ) * AddCircle.fourier l x := by
    rw [map_sum]
    refine Finset.sum_nbij' (fun l => -l) (fun l => -l) ?_ ?_ (fun l _ => neg_neg l)
      (fun l _ => neg_neg l) fun l _ => ?_
    · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
    · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
    · rw [map_mul, Complex.conj_ofReal, omega_neg, AddCircle.fourier_neg]
  rw [← Complex.conj_eq_iff_re.mp h, symb, Complex.re_sum]
  simp only [Complex.re_ofReal_mul, cs]

theorem symb_eq (D : ℕ) (x : UnitAddCircle) :
    symb D x = 1 - ∑ j ∈ Icc 1 D, (p D j : ℝ) * cs j x := by
  have hc : cs 0 x = 1 := by simp [cs]
  rw [symb, sum_Icc_symm (fun l => omega D l * cs l x), omega_zero, hc, one_mul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [omega_neg, cs_neg, omega_nat D (Finset.mem_Icc.mp hj).1]; ring

theorem symb_nonneg {D : ℕ} (hD : 1 ≤ D) (x : UnitAddCircle) : 0 ≤ symb D x := by
  have h1 : ∑ j ∈ Icc 1 D, (p D j : ℝ) = 1 := by exact_mod_cast sum_p hD
  rw [symb_eq, ← h1, sub_nonneg]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (by exact_mod_cast p_nonneg D j) (cs_le_one j x)

/-- Equation (5.12): `ω̃ ≤ 1 + 2 / H_D`. -/
theorem symb_le {D : ℕ} (hD : 1 ≤ D) (x : UnitAddCircle) : symb D x ≤ 1 + 2 / H D := by
  have hH : (0 : ℝ) < H D := by exact_mod_cast H_pos hD
  have hsum : -2 ≤ ∑ j ∈ Icc 1 D, cs j x / j := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hy : (y : UnitAddCircle) = ((y - round y : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, sub_eq_self.mpr]
      exact AddCircle.coe_eq_zero_iff _ |>.mpr ⟨round y, by simp⟩
    have hc (j : ℕ) : cs j (y : UnitAddCircle) = Real.cos (2 * Real.pi * j * |y - round y|) := by
      rw [hy, cs, AddCircle.fourier_coe_apply]
      have h : (2 * Real.pi * Complex.I * ((j : ℤ) : ℂ) * ((y - round y : ℝ) : ℂ) / ((1 : ℝ) : ℂ) : ℂ)
          = ((2 * Real.pi * j * (y - round y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.exp_ofReal_mul_I_re]
      rcases abs_cases (y - round y) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]
      · rw [h, ← Real.cos_neg]; congr 1; ring
    simp only [hc]
    rcases (abs_nonneg (y - round y)).eq_or_lt with h0 | h0
    · rw [← h0]
      have : 0 ≤ ∑ j ∈ Icc 1 D, Real.cos (2 * Real.pi * j * 0) / (j : ℝ) :=
        Finset.sum_nonneg fun j _ => by rw [mul_zero, Real.cos_zero]; positivity
      linarith
    · exact sum_cos_div_ge h0 (abs_sub_round y) D
  have e : ∑ j ∈ Icc 1 D, (p D j : ℝ) * cs j x = (∑ j ∈ Icc 1 D, cs j x / j) / H D := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [p]; push_cast
    rw [div_div, one_div_mul_eq_div]
  rw [symb_eq, e]
  have := div_le_div_of_nonneg_right hsum hH.le
  rw [neg_div] at this
  linarith

/-! ### Splitting the frequencies over `K` and its complement -/

/-- `T_{S, y}` for the complement `S` of `K`, as a function on `𝕋ᵐ`. -/
def TS (D : ℕ) (K : Finset (Fin m)) (y : ℝ) : UnitAddTorus (Fin m) → ℝ :=
  trigSum (boxOn Kᶜ D) (coef D y)

theorem boxOn_sym (A : Finset (Fin m)) (D : ℕ) : Sym (boxOn A D) := fun n hn => by
  rw [mem_boxOn] at hn ⊢
  exact ⟨fun i => by rw [Pi.neg_apply, Int.natAbs_neg]; exact hn.1 i,
    fun i hi => by rw [Pi.neg_apply, hn.2 i hi, neg_zero]⟩

theorem sum_box_split {A : Type*} [AddCommMonoid A] (D : ℕ) (K : Finset (Fin m))
    (g : (Fin m → ℤ) → A) :
    ∑ n ∈ box m D, g n = ∑ l ∈ boxOn K D, ∑ n ∈ boxOn Kᶜ D, g (l + n) := by
  rw [← Finset.sum_product', ← boxOn_univ]
  refine Finset.sum_bij'
    (fun n _ => ((fun i => if i ∈ K then n i else 0), fun i => if i ∈ K then 0 else n i))
    (fun q _ => q.1 + q.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    have h := (mem_boxOn.mp hn).1
    rw [Finset.mem_product, mem_boxOn, mem_boxOn]
    refine ⟨⟨fun i => ?_, fun i hi => ite_eq_right hi⟩, fun i => ?_, fun i hi => ?_⟩
    · dsimp only; split_ifs
      · exact h i
      · simp
    · dsimp only; split_ifs
      · simp
      · exact h i
    · exact ite_eq_left (by simpa using hi)
  · rintro ⟨l, n⟩ hq
    rw [Finset.mem_product, mem_boxOn, mem_boxOn] at hq
    rw [mem_boxOn]
    refine ⟨fun i => ?_, fun i hi => absurd (mem_univ i) hi⟩
    by_cases hi : i ∈ K
    · have := hq.2.2 i (by simpa using hi)
      dsimp only at this ⊢
      rw [Pi.add_apply, this, add_zero]; exact hq.1.1 i
    · have := hq.1.2 i hi
      dsimp only at this ⊢
      rw [Pi.add_apply, this, zero_add]; exact hq.2.1 i
  · intro n _; ext i; by_cases hi : i ∈ K <;> simp [hi]
  · rintro ⟨l, n⟩ hq
    rw [Finset.mem_product, mem_boxOn, mem_boxOn] at hq
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · by_cases hi : i ∈ K
      · have := hq.2.2 i (by simpa using hi)
        dsimp only at this ⊢
        rw [ite_eq_left hi, Pi.add_apply, this, add_zero]
      · have := hq.1.2 i hi
        dsimp only at this ⊢
        rw [ite_eq_right hi, this]
    · by_cases hi : i ∈ K
      · have := hq.2.2 i (by simpa using hi)
        dsimp only at this ⊢
        rw [ite_eq_left hi, this]
      · have := hq.1.2 i hi
        dsimp only at this ⊢
        rw [ite_eq_right hi, Pi.add_apply, this, zero_add]
  · intro n _
    congr 1
    ext i; by_cases hi : i ∈ K <;> simp [hi]

theorem coef_split {D : ℕ} {K : Finset (Fin m)} {l n : Fin m → ℤ} (hl : l ∈ boxOn K D)
    (hn : n ∈ boxOn Kᶜ D) (y : ℝ) :
    coef D y (l + n) = omegaProd D l * coef D (y - l1 l) n := by
  have h (i : Fin m) : l i = 0 ∨ n i = 0 := by
    by_cases hi : i ∈ K
    · exact Or.inr ((mem_boxOn.mp hn).2 i (by simpa using hi))
    · exact Or.inl ((mem_boxOn.mp hl).2 i hi)
  have h1 : l1 (l + n) = l1 l + l1 n := by
    rw [l1, l1, l1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h i with h | h <;> simp [h]
  have h2 : omegaProd D (l + n) = omegaProd D l * omegaProd D n := by
    rw [omegaProd, omegaProd, omegaProd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases h i with h | h <;> simp [h, omega_zero]
  rw [coef, coef, h1, h2, Nat.cast_add, ← sub_sub]
  ring

/-- Sorting the terms of `T` by the components of the frequencies on `K`. -/
theorem T_split (D B : ℕ) (K : Finset (Fin m)) (x : UnitAddTorus (Fin m)) :
    (T D B x : ℂ) = ∑ l ∈ boxOn K D,
      (omegaProd D l : ℂ) * mFourier l x * (TS D K ((B : ℝ) - l1 l) x : ℂ) := by
  rw [T, trigSum_ofReal (box_sym m D) (coef_neg D _), sum_box_split D K]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [TS, trigSum_ofReal (boxOn_sym _ D) (coef_neg D _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [coef_split hl hn, mFourier_add]
  push_cast; ring

/-- `∑_{l ∈ ℤ^K} ω_l e(l · x) = ∏_{i ∈ K} ω̃(xᵢ)`. -/
theorem sum_symb (D : ℕ) (K : Finset (Fin m)) (x : UnitAddTorus (Fin m)) :
    ∑ l ∈ boxOn K D, (omegaProd D l : ℂ) * mFourier l x = ((∏ i ∈ K, symb D (x i) : ℝ) : ℂ) := by
  have h (l : Fin m → ℤ) : (omegaProd D l : ℂ) * mFourier l x =
      ∏ i, (omega D (l i) : ℂ) * AddCircle.fourier (l i) (x i) := by
    rw [Finset.prod_mul_distrib, omegaProd]
    push_cast
    rfl
  simp only [h]
  rw [prod_boxOn K D (fun i l => (omega D l : ℂ) * AddCircle.fourier l (x i))
    fun i => by simp [omega_zero]]
  push_cast
  exact Finset.prod_congr rfl fun i _ => (symb_ofReal D (x i)).symm

/-- `∑_{l ∈ ℤ^K} |ω_l| = 2^{|K|}`. -/
theorem sum_abs_boxOn {D : ℕ} (hD : 1 ≤ D) (K : Finset (Fin m)) :
    ∑ l ∈ boxOn K D, |omegaProd D l| = 2 ^ K.card := by
  simp only [omegaProd, Finset.abs_prod]
  rw [prod_boxOn K D (fun _ l => |omega D l|) fun _ => by simp [omega_zero]]
  simp [sum_abs_omega hD]

theorem l1_le_of_mem_boxOn {D : ℕ} {K : Finset (Fin m)} {l : Fin m → ℤ} (hl : l ∈ boxOn K D) :
    l1 l ≤ K.card * D := by
  rw [mem_boxOn] at hl
  rw [l1, ← Finset.sum_subset (Finset.subset_univ K) fun i _ hi => by rw [hl.2 i hi]; rfl]
  exact (Finset.sum_le_card_nsmul _ _ D fun i _ => hl.1 i).trans (by rw [smul_eq_mul])

/-- The pointwise comparison of `T` with `T♭`. -/
theorem T_sq_le_split {D : ℕ} (hD : 1 ≤ D) (B : ℕ) (K : Finset (Fin m)) {δ : ℝ} (hδ : 0 < δ)
    (x : UnitAddTorus (Fin m)) :
    T D B x ^ 2 ≤ (1 + δ) * (1 + 2 / H D) ^ (2 * K.card) * TS D K B x ^ 2 +
      (1 + 1 / δ) * 2 ^ K.card * ∑ l ∈ boxOn K D,
        |omegaProd D l| * (TS D K ((B : ℝ) - l1 l) x - TS D K B x) ^ 2 := by
  have hH : (0 : ℝ) < H D := by exact_mod_cast H_pos hD
  set A : ℝ := (1 + 2 / H D) ^ K.card with hA
  have hA0 : 0 ≤ A := by positivity
  set Δ : (Fin m → ℤ) → ℝ := fun l => TS D K ((B : ℝ) - l1 l) x - TS D K B x with hΔ
  have hsplit : (T D B x : ℂ) = ((∏ i ∈ K, symb D (x i) : ℝ) : ℂ) * (TS D K B x : ℂ) +
      ∑ l ∈ boxOn K D, (omegaProd D l : ℂ) * mFourier l x * (Δ l : ℂ) := by
    rw [T_split D B K, ← sum_symb, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hΔ]; push_cast; ring
  have h1 : ‖((∏ i ∈ K, symb D (x i) : ℝ) : ℂ) * (TS D K B x : ℂ)‖ ≤ A * |TS D K B x| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Finset.prod_nonneg fun i _ => symb_nonneg hD _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [hA, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => symb_nonneg hD _) fun i _ => symb_le hD _
  have h2 : ‖∑ l ∈ boxOn K D, (omegaProd D l : ℂ) * mFourier l x * (Δ l : ℂ)‖ ≤
      ∑ l ∈ boxOn K D, |omegaProd D l| * |Δ l| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have h3 : ‖mFourier l x‖ ≤ 1 := by
      have : ‖mFourier l x‖ = ∏ i, ‖AddCircle.fourier (l i) (x i)‖ := by
        change ‖∏ i, AddCircle.fourier (l i) (x i)‖ = _
        rw [norm_prod]
      rw [this]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
        simp [AddCircle.fourier_apply]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) h3) (abs_nonneg _)
  set E₁ := ∑ l ∈ boxOn K D, |omegaProd D l| * |Δ l| with hE
  have hE0 : 0 ≤ E₁ := Finset.sum_nonneg fun _ _ => by positivity
  have h3 : |T D B x| ≤ A * |TS D K B x| + E₁ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hsplit]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have h4 : E₁ ^ 2 ≤ 2 ^ K.card * ∑ l ∈ boxOn K D, |omegaProd D l| * Δ l ^ 2 := by
    rw [← sum_abs_boxOn hD K, hE]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => abs_nonneg _)
      (fun _ _ => by positivity) fun l _ => le_of_eq ?_
    rw [mul_pow, sq_abs (Δ l)]; ring
  have h5 : T D B x ^ 2 ≤ (A * |TS D K B x| + E₁) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h6 (a b : ℝ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 := by
    have : (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 - (a + b) ^ 2 = (δ * a - b) ^ 2 / δ := by
      field_simp; ring
    have h : 0 ≤ (δ * a - b) ^ 2 / δ := by positivity
    linarith
  refine h5.trans ((h6 _ _).trans ?_)
  rw [mul_pow, sq_abs, ← mul_assoc, hA, ← pow_mul, mul_comm K.card 2, mul_assoc (1 + 1 / δ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by positivity))

/-! ### The mass near an additional slab -/

/-- What Lemmas 5.9 to 5.11 use about the core speeds and the parameters: every nonzero relation of
`v` is at least `2B + ρ` long. -/
structure Core (v : Fin m → ℤ) (D B : ℕ) (ρ θ : ℝ) : Prop where
  one_le : 1 ≤ D
  two_le : 2 ≤ H D
  sep_pos : 0 < ρ
  tilt_nonneg : 0 ≤ θ
  tilt_le : θ * (2 * D) ≤ 1
  relation : ∀ w : Fin m → ℤ, w ≠ 0 → ∑ i, w i * v i = 0 → 2 * B + ρ ≤ l1 w

/-- The conclusion of Lemma 5.8: a vector that vanishes on `K`, has entries at most `2D` and
completes `qu` with `0 < |q| ≤ Q` has at least `s₀` nonzero entries. -/
def NoShort (v : Fin m → ℤ) (D Q s₀ : ℕ) (u : ℤ) (K : Finset (Fin m)) : Prop :=
  ∀ w : Fin m → ℤ, (∀ i ∈ K, w i = 0) → (∀ i, (w i).natAbs ≤ 2 * D) →
    ∀ q : ℤ, q ≠ 0 → q.natAbs ≤ Q → ∑ i, w i * v i = q * u → s₀ ≤ suppCard w

/-- The factor `√(3 e^{-θρ/2 + mθ²V}) + (2 / H_D)^{s₀}` of Lemma 5.10. -/
def orbErr (m D s₀ : ℕ) (θ ρ : ℝ) : ℝ := √(3 * sepBound m D θ ρ) + (2 / H D) ^ s₀

theorem orbErr_nonneg {D : ℕ} (hD : 1 ≤ D) (m s₀ : ℕ) (θ ρ : ℝ) : 0 ≤ orbErr m D s₀ θ ρ := by
  have hH : (0 : ℝ) < H D := by exact_mod_cast H_pos hD
  rw [orbErr]; positivity

theorem continuous_trigSum (N : Finset (Fin m → ℤ)) (c : (Fin m → ℤ) → ℝ) :
    Continuous (trigSum N c) :=
  continuous_finsetSum _ fun n _ =>
    continuous_const.mul (Complex.continuous_re.comp (mFourier n).continuous)

section Mass

variable {v : Fin m → ℤ} {D B Q s₀ : ℕ} {ρ θ : ℝ} {K : Finset (Fin m)} {u : ℤ}

/-- **Lemma 5.11 (i)** for real sums over the frequencies that vanish on `K`. -/
theorem Core.integral_trigSum_le (h : Core v D B ρ θ) (hK : NoShort v D Q s₀ u K) (hQ : 1 ≤ Q)
    {ρ' c : ℝ} (hρ' : 0 ≤ ρ') (hc : 0 < c) (φ : Fin m → ℝ) (φ' : ℝ)
    {b : (Fin m → ℤ) → ℝ} (hb : ∀ n, b (-n) = b n) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hbζ : ∀ n, |b n| ≤ ζ * |omegaProd D n|) (hbB : ∀ n, b n ≠ 0 → l1 n ≤ B) :
    ∫ t in (0 : ℝ)..1, slabMaj Q ρ' c (u * t + φ') *
        trigSum (boxOn Kᶜ D) b (orb (fun i => v i) φ t) ^ 2 ≤
      2 * ρ' / c * (∑ n ∈ boxOn Kᶜ D, b n ^ 2 +
        Q * (ζ ^ 2 * (orbErr m D s₀ θ ρ * (Omega D : ℝ) ^ m))) := by
  set N := (boxOn Kᶜ D).filter fun n => l1 n ≤ B with hN
  have hO : (0 : ℝ) < Omega D := by exact_mod_cast Omega_pos D
  have hκ := orbErr_nonneg h.one_le m s₀ θ ρ
  have hNB (n : Fin m → ℤ) (hn : n ∈ N) : l1 n ≤ B := (Finset.mem_filter.mp hn).2
  have e (x : UnitAddTorus (Fin m)) :
      trigSum (boxOn Kᶜ D) b x ^ 2 = ‖charSum N (fun n => (b n : ℂ)) x‖ ^ 2 := by
    have h1 : (trigSum (boxOn Kᶜ D) b x : ℂ) = charSum N (fun n => (b n : ℂ)) x := by
      rw [trigSum_ofReal (boxOn_sym _ D) hb, charSum, hN, Finset.sum_filter_of_ne]
      intro n _ hn
      exact hbB n fun h0 => hn (by rw [h0, Complex.ofReal_zero, zero_mul])
    rw [← h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hG : Continuous fun t : ℝ =>
      ‖charSum N (fun n => (b n : ℂ)) (orb (fun i => v i) φ t)‖ ^ 2 :=
    ((continuous_charSum _ _).comp (continuous_orb _ φ)).norm.pow 2
  have ha (n : Fin m → ℤ) (_ : n ∈ N) : ‖(b n : ℂ)‖ ≤ ζ * |omegaProd D n| := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hbζ n
  simp only [e]
  refine (integral_slabMaj_mul_le hQ hρ' hc hG u φ' (A := ∑ n ∈ boxOn Kᶜ D, b n ^ 2)
    (by positivity) ?_ fun q hq hqQ => ?_)
  · refine (norm_orb_coef_zero_le hNB (fun w h0 hw => ?_) _ φ).trans ?_
    · have h1 := h.relation w h0 hw
      have h2 := h.sep_pos
      exact_mod_cast (by linarith : (2 * B : ℝ) < l1 w)
    · simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => sq_nonneg _
  · refine (norm_orb_coef_le hζ ha v φ (q * u)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg ζ))
    exact pair_sum_le h.one_le h.two_le h.sep_pos h.tilt_nonneg h.tilt_le h.relation
      (fun w h1 h2 h3 => hK w h1 h2 q hq hqQ h3) (Finset.filter_subset _ _) hNB

theorem coef_abs_le (D : ℕ) {B : ℕ} {y : ℝ} (hy : y ≤ B) (n : Fin m → ℤ) :
    |coef D y n| ≤ B * |omegaProd D n| := by
  rw [coef, abs_mul, abs_of_nonneg (le_max_right _ _)]
  refine mul_le_mul_of_nonneg_right (max_le ?_ B.cast_nonneg) (abs_nonneg _)
  linarith [(l1 n).cast_nonneg (α := ℝ)]

theorem coef_support {D B : ℕ} {y : ℝ} (hy : y ≤ B) {n : Fin m → ℤ} (hn : coef D y n ≠ 0) :
    l1 n ≤ B := by
  by_contra h
  refine hn ?_
  have : (B : ℝ) ≤ l1 n := by exact_mod_cast (by omega : B ≤ l1 n)
  rw [coef, max_eq_right (by linarith), zero_mul]

theorem coef_sub_abs_le (D : ℕ) (y : ℝ) {j : ℝ} (hj : 0 ≤ j) (n : Fin m → ℤ) :
    |coef D (y - j) n - coef D y n| ≤ j * |omegaProd D n| := by
  rw [coef, coef, ← sub_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  rw [show y - j - (l1 n : ℝ) - (y - l1 n) = -j by ring, abs_neg, abs_of_nonneg hj]

/-- `∫ T² = ∑ coef²`. -/
theorem integral_T_sq_eq (m D B : ℕ) : ∫ x, (T D B : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m =
    ∑ n ∈ box m D, coef D B n ^ 2 := by
  rw [T, trigSum_integral_sq (box_sym m D) (coef_neg D _)]

/-- **Lemma 5.11 (ii)** with an explicit error term. -/
theorem Core.integral_T_sq_le (h : Core v D B ρ θ) (hK : NoShort v D Q s₀ u K) (hQ : 1 ≤ Q)
    {p : ℕ} (hp : K.card ≤ p) {ρ' c δ : ℝ} (hρ' : 0 ≤ ρ') (hc : 0 < c) (hδ : 0 < δ)
    (φ : Fin m → ℝ) (φ' : ℝ) :
    ∫ t in (0 : ℝ)..1, slabMaj Q ρ' c (u * t + φ') * T D B (orb (fun i => v i) φ t) ^ 2 ≤
      2 * ρ' / c * ((1 + δ) * (1 + 2 / H D) ^ (2 * p) *
          (∫ x, (T D B : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m +
            Q * (B ^ 2 * (orbErr m D s₀ θ ρ * (Omega D : ℝ) ^ m))) +
        (1 + 1 / δ) * 4 ^ p * ((p * D) ^ 2 * (Omega D : ℝ) ^ m * (1 + Q * orbErr m D s₀ θ ρ))) := by
  have hD := h.one_le
  have hH : (0 : ℝ) < H D := by exact_mod_cast H_pos hD
  have hO : (0 : ℝ) < Omega D := by exact_mod_cast Omega_pos D
  have hκ := orbErr_nonneg hD m s₀ θ ρ
  set κ := orbErr m D s₀ θ ρ
  set 𝒦 := 2 * ρ' / c with h𝒦
  have h𝒦0 : 0 ≤ 𝒦 := by positivity
  set F : ℝ → ℝ := fun t => slabMaj Q ρ' c (u * t + φ') with hF
  have hFc : Continuous F := (continuous_slabMaj hQ ρ' c).comp (by fun_prop)
  have hF0 (t : ℝ) : 0 ≤ F t := slabMaj_nonneg Q hρ' hc _
  have hTc (N : Finset (Fin m → ℤ)) (b : (Fin m → ℤ) → ℝ) :
      Continuous fun t : ℝ => trigSum N b (orb (fun i => v i) φ t) :=
    (continuous_trigSum N b).comp (continuous_orb _ φ)
  set A₁ : ℝ := (1 + δ) * (1 + 2 / H D) ^ (2 * K.card) with hA₁
  set A₂ : ℝ := (1 + 1 / δ) * 2 ^ K.card with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  -- The two kinds of integrals.
  have hmain : ∫ t in (0 : ℝ)..1, F t * TS D K B (orb (fun i => v i) φ t) ^ 2 ≤
      𝒦 * (∫ x, (T D B : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m +
        Q * (B ^ 2 * (κ * (Omega D : ℝ) ^ m))) := by
    refine (h.integral_trigSum_le hK hQ hρ' hc φ φ' (coef_neg D _) (ζ := B) B.cast_nonneg
      (coef_abs_le D le_rfl) fun n hn => coef_support le_rfl hn).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) h𝒦0
    rw [integral_T_sq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (boxOn_subset _ D) fun _ _ _ => sq_nonneg _
  have hdiff (l : Fin m → ℤ) (hl : l ∈ boxOn K D) :
      ∫ t in (0 : ℝ)..1, F t * (TS D K ((B : ℝ) - l1 l) (orb (fun i => v i) φ t) -
        TS D K B (orb (fun i => v i) φ t)) ^ 2 ≤
          𝒦 * ((p * D) ^ 2 * (Omega D : ℝ) ^ m * (1 + Q * κ)) := by
    have hl1 : (l1 l : ℝ) ≤ p * D := by
      exact_mod_cast (l1_le_of_mem_boxOn hl).trans (Nat.mul_le_mul_right D hp)
    have hl0 : (0 : ℝ) ≤ l1 l := Nat.cast_nonneg _
    have e (x : UnitAddTorus (Fin m)) : TS D K ((B : ℝ) - l1 l) x - TS D K B x =
        trigSum (boxOn Kᶜ D) (fun n => coef D ((B : ℝ) - l1 l) n - coef D B n) x := by
      simp only [TS, trigSum, sub_mul, Finset.sum_sub_distrib]
    have hb (n : Fin m → ℤ) : |coef D ((B : ℝ) - l1 l) n - coef D B n| ≤
        (p * D) * |omegaProd D n| :=
      (coef_sub_abs_le D _ hl0 n).trans (mul_le_mul_of_nonneg_right hl1 (abs_nonneg _))
    simp only [e]
    refine (h.integral_trigSum_le hK hQ hρ' hc φ φ' (fun n => by simp only [coef_neg])
      (by positivity : (0 : ℝ) ≤ p * D) hb fun n hn => ?_).trans ?_
    · by_contra hlt
      refine hn ?_
      rw [of_not_not fun h0 => hlt (coef_support (by linarith) h0),
        of_not_not fun h0 => hlt (coef_support le_rfl h0), sub_zero]
    · refine mul_le_mul_of_nonneg_left ?_ h𝒦0
      have h1 : ∑ n ∈ boxOn Kᶜ D, (coef D ((B : ℝ) - l1 l) n - coef D B n) ^ 2 ≤
          (p * D) ^ 2 * (Omega D : ℝ) ^ m := by
        refine (Finset.sum_le_sum fun n _ => ?_ : _ ≤ ∑ n ∈ boxOn Kᶜ D,
          ((p : ℝ) * D) ^ 2 * omegaProd D n ^ 2).trans ?_
        · rw [← sq_abs, ← sq_abs (omegaProd D n), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb n) 2
        · rw [← Finset.mul_sum, sum_boxOn]
          exact mul_le_mul_of_nonneg_left (Omega_pow_le _ D) (by positivity)
      refine (add_le_add h1 le_rfl).trans (le_of_eq (by ring))
  -- Integrate the pointwise comparison.
  have hcl (l : Fin m → ℤ) : Continuous fun t : ℝ => A₂ * (|omegaProd D l| *
      (F t * (TS D K ((B : ℝ) - l1 l) (orb (fun i => v i) φ t) -
        TS D K B (orb (fun i => v i) φ t)) ^ 2)) :=
    continuous_const.mul (continuous_const.mul (hFc.mul (((hTc _ _).sub (hTc _ _)).pow 2)))
  have hcm : Continuous fun t : ℝ => A₁ * (F t * TS D K B (orb (fun i => v i) φ t) ^ 2) :=
    continuous_const.mul (hFc.mul ((hTc _ _).pow 2))
  have hpt (t : ℝ) : F t * T D B (orb (fun i => v i) φ t) ^ 2 ≤
      A₁ * (F t * TS D K B (orb (fun i => v i) φ t) ^ 2) + ∑ l ∈ boxOn K D, A₂ * (|omegaProd D l| *
        (F t * (TS D K ((B : ℝ) - l1 l) (orb (fun i => v i) φ t) -
          TS D K B (orb (fun i => v i) φ t)) ^ 2)) := by
    refine (mul_le_mul_of_nonneg_left (T_sq_le_split hD B K hδ _) (hF0 t)).trans (le_of_eq ?_)
    rw [mul_add, ← Finset.mul_sum, Finset.sum_congr rfl fun l _ => mul_left_comm _ (F t) _,
      ← Finset.mul_sum]
    ring
  have hint : ∫ t in (0 : ℝ)..1, F t * T D B (orb (fun i => v i) φ t) ^ 2 ≤
      A₁ * (𝒦 * (∫ x, (T D B : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m +
        Q * (B ^ 2 * (κ * (Omega D : ℝ) ^ m)))) +
      A₂ * (2 ^ K.card * (𝒦 * ((p * D) ^ 2 * (Omega D : ℝ) ^ m * (1 + Q * κ)))) := by
    refine (intervalIntegral.integral_mono_on zero_le_one
      ((hFc.mul ((hTc _ _).pow 2)).intervalIntegrable _ _)
      ((hcm.add (continuous_finsetSum _ fun l _ => hcl l)).intervalIntegrable _ _)
      fun t _ => hpt t).trans ?_
    simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (hcm.intervalIntegrable _ _)
      ((continuous_finsetSum _ fun l _ => hcl l).intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum fun l _ => (hcl l).intervalIntegrable _ _]
    simp only [intervalIntegral.integral_const_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left hmain hA₁0) ?_
    rw [← Finset.mul_sum, ← sum_abs_boxOn hD K, Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl =>
      mul_le_mul_of_nonneg_left (hdiff l hl) (abs_nonneg _)) hA₂0
  refine hint.trans ?_
  have hI : 0 ≤ ∫ x, (T D B : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m :=
    integral_nonneg fun _ => sq_nonneg _
  have h1 : A₁ ≤ (1 + δ) * (1 + 2 / H D) ^ (2 * p) := by
    rw [hA₁]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ (by omega)) (by positivity)
    linarith [(by positivity : (0 : ℝ) ≤ 2 / H D)]
  have h2 : A₂ * 2 ^ K.card ≤ (1 + 1 / δ) * 4 ^ p := by
    rw [hA₂, mul_assoc, ← mul_pow]
    norm_num
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hp) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 𝒦 *
    (∫ x, (T D B : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m +
      Q * (B ^ 2 * (κ * (Omega D : ℝ) ^ m))))
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 𝒦 *
    ((p * D) ^ 2 * (Omega D : ℝ) ^ m * (1 + Q * κ)))
  linarith

end Mass

end Taper

end Paper1
