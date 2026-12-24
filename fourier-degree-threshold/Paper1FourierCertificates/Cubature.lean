module

public import Paper1FourierCertificates.Averaging
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-! # Lower bounds for `d*` from finitely supported positive cubature

This is (b) ⇒ (c) of Proposition 2.2 for finitely supported measures, and the two explicit
measures giving `d*(m, r) ≥ 2` for `m ≥ 2` and `d*(6, r) ≥ 4` (Proposition 5.4 (i), (ii)). -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus Finset

variable {m : ℕ}

theorem integral_eq_cubature {ι : Type*} [Fintype ι] {d : ℕ} (w : ι → ℝ)
    (p : ι → UnitAddTorus (Fin m)) (h1 : ∑ j, w j = 1)
    (hn : ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∑ j, (w j : ℂ) * mFourier n (p j) = 0)
    {F : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ trigSpan m d) :
    ∫ x, F x ∂haar m = ∑ j, (w j : ℂ) * F (p j) := by
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, hl, rfl⟩ := h
    simp only
    rw [integral_char]
    split_ifs with h0
    · subst h0
      simp only [mFourier_zero, one_apply, mul_one]
      exact_mod_cast h1.symm
    · exact (hn n h0 hl).symm
  | zero => simp
  | add F G hF hG h₁ h₂ =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [integral_add (integrable_of_continuous (continuous_of_mem (trigSpan_le _ hF)))
      (integrable_of_continuous (continuous_of_mem (trigSpan_le _ hG))), h₁, h₂]
  | smul a F hF h =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a]
    rw [integral_const_mul, h, Finset.mul_sum]

/-- A finitely supported probability measure on the coordinate hyperplanes that annihilates every
nonconstant character of degree at most `d` rules out tests of degree at most `d`, for all radii. -/
theorem dStar_gt_of_cubature {ι : Type*} [Fintype ι] {d : ℕ} (w : ι → ℝ)
    (p : ι → UnitAddTorus (Fin m)) (h0 : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1)
    (hz : ∀ j, w j ≠ 0 → ∃ i, p j i = 0)
    (hn : ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∑ j, (w j : ℂ) * mFourier n (p j) = 0)
    (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) : ((d + 1 : ℕ) : ℕ∞) ≤ dStar m r := by
  refine le_iInf₂ fun e ⟨P, hP, ht⟩ => ?_
  by_contra hlt
  have hed : e ≤ d := by
    have : e < d + 1 := by exact_mod_cast not_le.mp hlt
    omega
  have h := integral_eq_cubature w p h1 hn (trigSpan_mono hed hP)
  rw [integral_complex_ofReal] at h
  have h' : ∫ x, P x ∂haar m = ∑ j, w j * P (p j) := by exact_mod_cast h
  have : ∑ j, w j * P (p j) ≤ 0 := Finset.sum_nonpos fun j _ => by
    by_cases hj : w j = 0
    · simp [hj]
    · obtain ⟨i, hi⟩ := hz j hj
      exact mul_nonpos_of_nonneg_of_nonpos (h0 j) (ht.nonpos _ ⟨i, by simpa [hi] using hr i⟩)
  exact absurd ht.mean_pos (by rw [h']; exact not_lt.mpr this)

/-! ### Characters at the points `0`, `1/2`, `±1/4` -/

theorem fourier_half (l : ℤ) :
    AddCircle.fourier l (((1 / 2 : ℝ) : UnitAddCircle)) = (-1 : ℂ) ^ l := by
  rw [AddCircle.fourier_coe_apply]
  conv_rhs => rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul]
  congr 1; push_cast; ring

theorem fourier_quarter (l : ℤ) :
    AddCircle.fourier l (((1 / 4 : ℝ) : UnitAddCircle)) = Complex.I ^ l := by
  rw [AddCircle.fourier_coe_apply]
  conv_rhs => rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_intCast_mul]
  congr 1; push_cast; ring

theorem fourier_neg_quarter (l : ℤ) :
    AddCircle.fourier l (((-1 / 4 : ℝ) : UnitAddCircle)) = (-Complex.I) ^ l := by
  rw [AddCircle.fourier_coe_apply]
  conv_rhs => rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_intCast_mul]
  congr 1; push_cast; ring

/-! ### Two points: `d*(m, r) ≥ 2` for `m ≥ 2` -/

/-- The points `(0, 1/2, …, 1/2)` and `(1/2, 0, …, 0)`. -/
def twoPt (m : ℕ) (b : Bool) : UnitAddTorus (Fin (m + 2)) :=
  fun i => if (i = 0) = (b = true) then 0 else ((1 / 2 : ℝ) : UnitAddCircle)

theorem two_le_dStar (m : ℕ) (r : Fin (m + 2) → ℝ) (hr : ∀ i, 0 ≤ r i) : 2 ≤ dStar (m + 2) r := by
  refine dStar_gt_of_cubature (d := 1) (fun _ : Bool => 1 / 2) (twoPt m) (fun _ => by norm_num)
    (by simp) ?_ ?_ r hr
  · rintro (_ | _) _
    · exact ⟨1, by simp [twoPt]⟩
    · exact ⟨0, by simp [twoPt]⟩
  · intro n hn hl
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    rw [Pi.zero_apply] at hi
    have hsum : (n i).natAbs + ∑ j ∈ univ.erase i, (n j).natAbs ≤ 1 := by
      rw [Finset.add_sum_erase _ (fun j => (n j).natAbs) (mem_univ i)]; exact hl
    have hni : (n i).natAbs = 1 := by have := Int.natAbs_pos.mpr hi; omega
    have hoff (j : Fin (m + 2)) (hj : j ≠ i) : n j = 0 := by
      have := Finset.single_le_sum (f := fun j => (n j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hj, mem_univ j⟩)
      change (n j).natAbs ≤ _ at this
      omega
    have hc (x : UnitAddTorus (Fin (m + 2))) : mFourier n x = AddCircle.fourier (n i) (x i) :=
      Finset.prod_eq_single i (fun j _ hj => by rw [hoff j hj, AddCircle.fourier_zero])
        fun h => absurd (mem_univ i) h
    have hm : (-1 : ℂ) ^ n i = -1 := by
      rcases Int.natAbs_eq (n i) with h | h <;> rw [h, hni] <;> norm_num
    rw [Fintype.sum_bool, hc, hc]
    by_cases h0 : i = 0
    · have e₁ : twoPt m true i = 0 := by simp [twoPt, h0]
      have e₂ : twoPt m false i = ((1 / 2 : ℝ) : UnitAddCircle) := by simp [twoPt, h0]
      rw [e₁, e₂, fourier_half, hm, AddCircle.fourier_eval_zero]; norm_num
    · have e₁ : twoPt m true i = ((1 / 2 : ℝ) : UnitAddCircle) := by simp [twoPt, h0]
      have e₂ : twoPt m false i = 0 := by simp [twoPt, h0]
      rw [e₁, e₂, fourier_half, hm, AddCircle.fourier_eval_zero]; norm_num

/-! ### The six-coordinate cubature of degree three -/

/-- Integer weight (in units of `1/180`) of a placement of the classes `0`, `1/2`, `±1/4` on the
six coordinates: `(q₀, q_{1/2}, q_±)` is `(1,1,4)`, `(1,4,1)`, `(4,1,1)` with total probabilities
`2/3`, `1/6`, `1/6`, each spread over its `30` arrangements. -/
def W (a b c d e f : Fin 3) : ℤ :=
  let N (v : Fin 3) : ℕ := (if a = v then 1 else 0) + (if b = v then 1 else 0) +
    (if c = v then 1 else 0) + (if d = v then 1 else 0) + (if e = v then 1 else 0) +
    (if f = v then 1 else 0)
  if N 0 = 1 ∧ N 2 = 4 then 4 else if N 0 = 1 ∧ N 2 = 1 then 1
    else if N 0 = 4 ∧ N 2 = 1 then 1 else 0

/-- Mean value of `e(ℓy)` over each class, for `ℓ` zero, odd, or `±2`. -/
def V (p κ : Fin 3) : ℤ := ![![1, 1, 1], ![1, -1, 1], ![1, 0, -1]] p κ

/-- The table of moments in the proof of Proposition 5.4 (ii), checked by the kernel. -/
theorem moment_check : ∀ k₀ k₁ k₂ k₃ k₄ k₅ : Fin 3,
    0 < k₀.val + k₁.val + k₂.val + k₃.val + k₄.val + k₅.val →
    k₀.val + k₁.val + k₂.val + k₃.val + k₄.val + k₅.val ≤ 3 →
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, W a b c d e f *
      (V a k₀ * (V b k₁ * (V c k₂ * (V d k₃ * (V e k₄ * V f k₅))))) = 0 := by
  decide +kernel

theorem weight_sum : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, W a b c d e f = 180 := by decide +kernel

theorem weight_nonneg : ∀ a b c d e f, 0 ≤ W a b c d e f := by decide +kernel

theorem weight_zero : ∀ a b c d e f, W a b c d e f ≠ 0 →
    a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 ∨ e = 0 ∨ f = 0 := by decide +kernel

/-- The point of `ℝ/ℤ` for a class and a sign. -/
def pt (p : Fin 3) (s : Bool) : UnitAddCircle :=
  ![0, ((1 / 2 : ℝ) : UnitAddCircle),
    if s then ((1 / 4 : ℝ) : UnitAddCircle) else ((-1 / 4 : ℝ) : UnitAddCircle)] p

/-- The class of a frequency `|ℓ| ≤ 3`. -/
def cls (l : ℤ) : Fin 3 := if l = 0 then 0 else if l.natAbs = 2 then 2 else 1

theorem sum_sign (p : Fin 3) (l : ℤ) (hl : l.natAbs ≤ 3) :
    ∑ s : Bool, AddCircle.fourier l (pt p s) = 2 * (V p (cls l) : ℂ) := by
  have h₁ : -3 ≤ l := by omega
  have h₂ : l ≤ 3 := by omega
  have i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have im1 : Complex.I ^ (-1 : ℤ) = -Complex.I := by simp
  have im2 : Complex.I ^ (-2 : ℤ) = -1 := by rw [zpow_neg]; norm_cast; simp
  have im3 : Complex.I ^ (-3 : ℤ) = Complex.I := by rw [zpow_neg]; norm_cast; rw [i3]; simp
  have jm1 : (-Complex.I) ^ (-1 : ℤ) = Complex.I := by simp
  have jm2 : (-Complex.I) ^ (-2 : ℤ) = -1 := by rw [zpow_neg]; norm_cast; simp
  have jm3 : (-Complex.I) ^ (-3 : ℤ) = -Complex.I := by
    rw [zpow_neg]; norm_cast; rw [Odd.neg_pow (by decide), i3]; simp
  have j3 : (-Complex.I) ^ 3 = Complex.I := by rw [Odd.neg_pow (by decide), i3]; simp
  rw [Fintype.sum_bool]
  fin_cases p
  · simp only [pt, V, Fin.zero_eta, Matrix.cons_val_zero, AddCircle.fourier_eval_zero]
    interval_cases l <;> norm_num [cls]
  · change AddCircle.fourier l (((1 / 2 : ℝ) : UnitAddCircle)) +
      AddCircle.fourier l (((1 / 2 : ℝ) : UnitAddCircle)) = _
    rw [fourier_half]
    interval_cases l <;> norm_num [cls, V, zpow_neg]
  · change AddCircle.fourier l (((1 / 4 : ℝ) : UnitAddCircle)) +
      AddCircle.fourier l (((-1 / 4 : ℝ) : UnitAddCircle)) = _
    rw [fourier_quarter, fourier_neg_quarter]
    interval_cases l
    · rw [im3, jm3]; norm_num [cls, V]
    · rw [im2, jm2]; norm_num [cls, V]
    · rw [im1, jm1]; norm_num [cls, V]
    · norm_num [cls, V]
    · norm_num [cls, V]
    · norm_cast; norm_num [cls, V]
    · norm_cast; rw [i3, j3]; norm_num [cls, V]

/-- Index set of the atoms: a class for each coordinate, and a sign for each coordinate. -/
abbrev Atom := (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) × (Fin 6 → Bool)

/-- The class vector of an atom. -/
def Atom.cl (j : Atom) : Fin 6 → Fin 3 :=
  ![j.1.1, j.1.2.1, j.1.2.2.1, j.1.2.2.2.1, j.1.2.2.2.2.1, j.1.2.2.2.2.2]

/-- The integer weight of an atom. -/
def Atom.wt (j : Atom) : ℤ :=
  W j.1.1 j.1.2.1 j.1.2.2.1 j.1.2.2.2.1 j.1.2.2.2.2.1 j.1.2.2.2.2.2

theorem sixMoment (n : Fin 6 → ℤ) (hn : n ≠ 0) (hl : l1 n ≤ 3) :
    ∑ j : Atom, (j.wt : ℂ) * mFourier n (fun i => pt (j.cl i) (j.2 i)) = 0 := by
  have hle (i : Fin 6) : (n i).natAbs ≤ 3 :=
    (Finset.single_le_sum (f := fun i => (n i).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans hl
  have hs (c : Fin 6 → Fin 3) : ∑ s : Fin 6 → Bool, mFourier n (fun i => pt (c i) (s i))
      = 64 * ∏ i, (V (c i) (cls (n i)) : ℂ) := by
    change ∑ s : Fin 6 → Bool, ∏ i, AddCircle.fourier (n i) (pt (c i) (s i)) = _
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => univ)
      fun i s => AddCircle.fourier (n i) (pt (c i) s),
      Finset.prod_congr rfl fun i _ => sum_sign (c i) (n i) (hle i), Finset.prod_mul_distrib]
    norm_num
  have hcl (l : ℤ) (hl : l.natAbs ≤ 3) : (cls l).val ≤ l.natAbs ∧ (l ≠ 0 → 0 < (cls l).val) := by
    unfold cls; split_ifs <;> simp <;> omega
  have hpos : 0 < ∑ i, (cls (n i)).val := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ i, (hcl _ (hle i)).2 hi⟩
  have hle3 : ∑ i, (cls (n i)).val ≤ 3 :=
    (Finset.sum_le_sum fun i _ => (hcl _ (hle i)).1).trans hl
  rw [Fin.sum_univ_six] at hpos hle3
  have hk := congrArg (fun q : ℤ => (q : ℂ)) (moment_check _ _ _ _ _ _ hpos hle3)
  push_cast at hk
  rw [Fintype.sum_prod_type]
  simp only [Atom.wt, Atom.cl, ← Finset.mul_sum, hs]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_six]
  have := congrArg (fun q : ℂ => 64 * q) hk
  simp only [mul_zero, Finset.mul_sum] at this
  rw [← this]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  change (W a b c d e f : ℂ) * (64 * (V a _ * V b _ * V c _ * V d _ * V e _ * V f _)) = _
  ring

/-- Proposition 5.4 (ii): `d*(6, r) ≥ 4` for all radii. -/
theorem four_le_dStar_six (r : Fin 6 → ℝ) (hr : ∀ i, 0 ≤ r i) : 4 ≤ dStar 6 r := by
  have hsum : ∑ j : Atom, (j.wt : ℝ) / 11520 = 1 := by
    have h := congrArg (fun q : ℤ => (q : ℝ)) weight_sum
    push_cast at h
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp only [Atom.wt, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, h]
    norm_num
  refine dStar_gt_of_cubature (d := 3) (fun j : Atom => (j.wt : ℝ) / 11520)
    (fun j i => pt (j.cl i) (j.2 i)) (fun j => ?_) hsum (fun j hj => ?_) (fun n hn hl => ?_) r hr
  · have : (0 : ℝ) ≤ (j.wt : ℝ) := by exact_mod_cast weight_nonneg _ _ _ _ _ _
    positivity
  · have hw : W j.1.1 j.1.2.1 j.1.2.2.1 j.1.2.2.2.1 j.1.2.2.2.2.1 j.1.2.2.2.2.2 ≠ 0 := fun h =>
      hj (by simp [Atom.wt, h])
    rcases weight_zero _ _ _ _ _ _ hw with h | h | h | h | h | h
    · exact ⟨0, by change pt j.1.1 _ = 0; rw [h]; rfl⟩
    · exact ⟨1, by change pt j.1.2.1 _ = 0; rw [h]; rfl⟩
    · exact ⟨2, by change pt j.1.2.2.1 _ = 0; rw [h]; rfl⟩
    · exact ⟨3, by change pt j.1.2.2.2.1 _ = 0; rw [h]; rfl⟩
    · exact ⟨4, by change pt j.1.2.2.2.2.1 _ = 0; rw [h]; rfl⟩
    · exact ⟨5, by change pt j.1.2.2.2.2.2 _ = 0; rw [h]; rfl⟩
  · have h := sixMoment n hn hl
    have : ∑ j : Atom, (((j.wt : ℝ) / 11520 : ℝ) : ℂ) * mFourier n (fun i => pt (j.cl i) (j.2 i))
        = (∑ j : Atom, (j.wt : ℂ) * mFourier n (fun i => pt (j.cl i) (j.2 i))) / 11520 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [this, h, zero_div]

end Paper1
