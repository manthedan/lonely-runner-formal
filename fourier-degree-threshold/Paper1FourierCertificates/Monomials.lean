module

public import Paper1FourierCertificates.Averaging
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-! # Fourier coefficients of polynomials in `uᵢ = cos 2πxᵢ`

`cosᵏ = 2⁻ᵏ ∑ⱼ C(k, j) e((2j - k)x)`, so the generating function `∑ₙ f̂(n) t^{|supp n|}` of a
monomial in the `uᵢ` is a product over the coordinates. -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus Finset

variable {m : ℕ}

/-! ### Degrees -/

theorem IsTrigPoly.const (d : ℕ) (a : ℝ) : IsTrigPoly (m := m) d fun _ => a := by
  have : (fun _ : UnitAddTorus (Fin m) => ((a : ℝ) : ℂ)) = (a : ℂ) • ⇑(mFourier (0 : Fin m → ℤ)) := by
    ext x; simp [mFourier_zero]
  rw [IsTrigPoly, this]
  exact Submodule.smul_mem _ _ (char_mem_span (by simp [l1]))

theorem IsTrigPoly.add {d : ℕ} {P Q : UnitAddTorus (Fin m) → ℝ} (hP : IsTrigPoly d P)
    (hQ : IsTrigPoly d Q) : IsTrigPoly d fun x => P x + Q x := by
  simp only [IsTrigPoly, Complex.ofReal_add]
  exact Submodule.add_mem _ hP hQ

theorem IsTrigPoly.sub {d : ℕ} {P Q : UnitAddTorus (Fin m) → ℝ} (hP : IsTrigPoly d P)
    (hQ : IsTrigPoly d Q) : IsTrigPoly d fun x => P x - Q x := by
  simp only [IsTrigPoly, Complex.ofReal_sub]
  exact Submodule.sub_mem _ hP hQ

theorem IsTrigPoly.mul {d e : ℕ} {P Q : UnitAddTorus (Fin m) → ℝ} (hP : IsTrigPoly d P)
    (hQ : IsTrigPoly e Q) : IsTrigPoly (d + e) fun x => P x * Q x := by
  simp only [IsTrigPoly, Complex.ofReal_mul]
  exact mul_mem hP hQ

theorem IsTrigPoly.sq {d : ℕ} {P : UnitAddTorus (Fin m) → ℝ} (hP : IsTrigPoly d P) :
    IsTrigPoly (d + d) fun x => P x ^ 2 := by
  simp only [_root_.sq]; exact hP.mul hP

theorem IsTrigPoly.const_mul {d : ℕ} {P : UnitAddTorus (Fin m) → ℝ} (a : ℝ) (hP : IsTrigPoly d P) :
    IsTrigPoly d fun x => a * P x := by
  simp only [IsTrigPoly, Complex.ofReal_mul]
  exact Submodule.smul_mem _ (a : ℂ) hP

/-! ### Powers of the cosine -/

theorem u_ofReal (x : UnitAddCircle) :
    (u x : ℂ) = (AddCircle.fourier 1 x + AddCircle.fourier (-1) x) / 2 := by
  rw [u, AddCircle.fourier_neg, Complex.re_eq_add_conj]

theorem fourier_nsmul (j : ℕ) (l : ℤ) (x : UnitAddCircle) :
    AddCircle.fourier l x ^ j = AddCircle.fourier (j * l) x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, ← AddCircle.fourier_add]; congr 2; push_cast; ring

theorem u_pow (k : ℕ) (x : UnitAddCircle) :
    (u x : ℂ) ^ k = ∑ j ∈ range (k + 1), ((k.choose j : ℂ) / 2 ^ k) *
      AddCircle.fourier (2 * (j : ℤ) - k) x := by
  rw [u_ofReal, div_pow, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [fourier_nsmul, fourier_nsmul, ← AddCircle.fourier_add, Nat.cast_sub hjk]
  rw [show (j : ℤ) * 1 + ((k : ℤ) - j) * -1 = 2 * (j : ℤ) - k by ring]
  ring

/-- `∑_ℓ ĝ(ℓ) t^{[ℓ ≠ 0]}` for `g = cosᵏ`. -/
def psi1 (k : ℕ) (t : ℂ) : ℂ :=
  ∑ j ∈ range (k + 1), ((k.choose j : ℂ) / 2 ^ k) * if 2 * (j : ℤ) - k ≠ 0 then t else 1

theorem psi1_zero (t : ℂ) : psi1 0 t = 1 := by simp [psi1]
theorem psi1_one (t : ℂ) : psi1 1 t = t := by
  simp [psi1, Finset.sum_range_succ]; ring
theorem psi1_two (t : ℂ) : psi1 2 t = 1 / 2 + 1 / 2 * t := by
  simp [psi1, Finset.sum_range_succ]; ring
theorem psi1_three (t : ℂ) : psi1 3 t = t := by
  norm_num [psi1, Finset.sum_range_succ, Nat.choose]; ring
theorem psi1_four (t : ℂ) : psi1 4 t = 3 / 8 + 5 / 8 * t := by
  norm_num [psi1, Finset.sum_range_succ, Nat.choose]; ring

/-- The monomial `∏ uᵢ^{kᵢ}`. -/
def mono (k : Fin m → ℕ) (x : UnitAddTorus (Fin m)) : ℝ := ∏ i, u (x i) ^ k i

theorem mono_expand (k : Fin m → ℕ) :
    (fun x => (mono k x : ℂ)) = ∑ j ∈ Fintype.piFinset fun i => range (k i + 1),
      (∏ i, (((k i).choose (j i) : ℂ) / 2 ^ k i)) • ⇑(mFourier fun i => 2 * (j i : ℤ) - k i) := by
  ext x
  rw [Finset.sum_apply, mono]
  push_cast
  rw [Finset.prod_congr rfl fun i _ => u_pow (k i) (x i), Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]
  rfl

theorem mono_mem (k : Fin m → ℕ) : (fun x => (mono k x : ℂ)) ∈ Trig m := by
  rw [mono_expand]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (char_mem _)

theorem pow_suppCard (t : ℂ) (n : Fin m → ℤ) :
    t ^ suppCard n = ∏ i, if n i ≠ 0 then t else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, suppCard]

theorem psi_mono (k : Fin m → ℕ) (t : ℂ) :
    wsum (fun n => t ^ suppCard n) (fun x => (mono k x : ℂ)) = ∏ i, psi1 (k i) t := by
  rw [mono_expand, wsum_sum _ _ _ fun j _ => Submodule.smul_mem _ _ (char_mem _)]
  simp only [wsum_smul, wsum_char, pow_suppCard, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum (fun i => range (k i + 1)) fun i (j : ℕ) =>
    (((k i).choose j : ℂ) / 2 ^ k i) * if 2 * (j : ℤ) - k i ≠ 0 then t else 1]
  rfl

/-- The polynomial in the `uᵢ` with integer coefficient table `T`. -/
def tableVal (T : List (ℤ × (Fin m → ℕ))) (x : UnitAddTorus (Fin m)) : ℝ :=
  (T.map fun p => (p.1 : ℝ) * mono p.2 x).sum

theorem psi_table (T : List (ℤ × (Fin m → ℕ))) (t : ℂ) :
    (fun x => (tableVal T x : ℂ)) ∈ Trig m ∧
    wsum (fun n => t ^ suppCard n) (fun x => (tableVal T x : ℂ))
      = (T.map fun p => (p.1 : ℂ) * ∏ i, psi1 (p.2 i) t).sum := by
  induction T with
  | nil =>
    have : (fun x : UnitAddTorus (Fin m) => ((tableVal [] x : ℝ) : ℂ)) = 0 := by
      ext x; simp [tableVal]
    rw [this]
    exact ⟨Submodule.zero_mem _, by simp [wsum_zero]⟩
  | cons p T ih =>
    have : (fun x => (tableVal (p :: T) x : ℂ)) =
        (p.1 : ℂ) • (fun x => (mono p.2 x : ℂ)) + fun x => (tableVal T x : ℂ) := by
      ext x; simp [tableVal]
    rw [this]
    refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ (mono_mem _)) ih.1, ?_⟩
    rw [wsum_add _ (Submodule.smul_mem _ _ (mono_mem _)) ih.1, wsum_smul, psi_mono, ih.2]
    simp

/-- If `∑ₙ F̂(n) t^{|supp n|} = ∑_{s < N} a_s t^s` for all `t`, then `a_s` is the sum of the
coefficients with support size `s`, so weights depending on `|supp n|` alone can be read off. -/
theorem wsum_of_psi {F : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ Trig m) {N : ℕ} (a : Fin N → ℂ)
    (h : ∀ t : ℂ, wsum (fun n => t ^ suppCard n) F = ∑ s, a s * t ^ (s : ℕ)) (g : ℕ → ℂ) :
    wsum (fun n => g (suppCard n)) F = ∑ s, a s * g s := by
  have hs (w : (Fin m → ℤ) → ℂ) : wsum w F =
      ∑ n ∈ (coeff_finite hF).toFinset, mFourierCoeff F n * w n :=
    finsum_eq_sum_of_support_subset _ fun n hn => by
      rw [Set.Finite.coe_toFinset]
      exact fun h0 => hn (by simp only [h0, zero_mul])
  let L : Polynomial ℂ →ₗ[ℂ] ℂ := Polynomial.lsum fun s => g s • LinearMap.id
  have hL (s : ℕ) (c : ℂ) : L (Polynomial.monomial s c) = c * g s := by
    simp [L, Polynomial.lsum_apply, Polynomial.sum_monomial_index, mul_comm]
  have hpoly : ∑ n ∈ (coeff_finite hF).toFinset, Polynomial.monomial (suppCard n) (mFourierCoeff F n)
      = ∑ s : Fin N, Polynomial.monomial (s : ℕ) (a s) := by
    refine Polynomial.funext fun t => ?_
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [← h t, hs]
  have := congrArg L hpoly
  rw [map_sum, map_sum] at this
  simp only [hL] at this
  rw [hs, this]

end Paper1
