module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fourier estimates for the expansion step in the Alon–Dubiner argument. -/

public section

namespace UniformCount.Expansion
open Finset
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {G ι : Type} [AddCommGroup G] [Fintype G]

/-- Expand the Fourier mass of a multiset, weighted by a translation character. -/
theorem correlation (s : Finset ι) (a : ι → G) (ψ : AddChar G ℂ) (t : G) :
    ‖∑ i ∈ s, ψ (a i)‖ ^ 2 * (ψ t).re =
      ∑ i ∈ s, ∑ k ∈ s, (ψ (a i + t - a k)).re := by
  have h : ((‖∑ i ∈ s, ψ (a i)‖ ^ 2 : ℝ) : ℂ) * ψ t =
      ∑ i ∈ s, ∑ k ∈ s, ψ (a i + t - a k) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, mul_right_comm]
    simp_rw [sum_mul, mul_sum, AddChar.map_sub_eq_div, div_eq_mul_inv,
      AddChar.inv_apply_eq_conj, AddChar.map_add_eq_mul]
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum] using congrArg Complex.re h

variable [Module (ZMod p) G]

private noncomputable def restrictChar (ψ : AddChar G ℂ) : G →+ AddChar (ZMod p) ℂ where
  toFun g := ψ.compAddMonoidHom
    { toFun := fun t : ZMod p => t • g
      map_zero' := zero_smul _ _
      map_add' := fun x y => add_smul x y _ }
  map_zero' := by
    apply AddChar.ext
    intro x
    simp
  map_add' := by
    intro x y
    apply AddChar.ext
    intro t
    simp [smul_add, AddChar.map_add_eq_mul]

private noncomputable def proj (ψ : AddChar G ℂ) : G →ₗ[ZMod p] ZMod p :=
  AddMonoidHom.toZModLinearMap p
    (AddChar.zmodAddEquiv.symm.toAddMonoidHom.comp (restrictChar ψ))

omit [Fintype G] in
private theorem proj_ne_zero {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    proj (p := p) ψ ≠ 0 := by
  intro h
  apply hψ
  apply AddChar.ext
  intro x
  have hx : AddChar.zmodAddEquiv.symm (restrictChar (p := p) ψ x) = 0 :=
    DFunLike.congr_fun h x
  have he := ((AddChar.zmodAddEquiv (n := p)).symm.map_eq_zero_iff).mp hx
  have h1 : ψ ((1 : ZMod p) • x) = 1 := DFunLike.congr_fun he 1
  simpa using h1

omit [Fintype G] in
private theorem orbit_sum (ψ : AddChar G ℂ) (x : G) :
    ∑ j ∈ range p, (ψ (j • x)).re =
      if proj (p := p) ψ x = 0 then (p : ℝ) else 0 := by
  classical
  let χ := restrictChar (p := p) ψ x
  have h : ∑ j ∈ range p, ψ (j • x) = ∑ j, χ j := by
    refine sum_bij (fun i _ => (i : ZMod p)) (by simp) ?_ ?_ ?_
    · intro i hi j hj hij
      simpa [ZMod.val_natCast_of_lt (mem_range.mp hi),
        ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val hij
    · exact fun b _ => ⟨b.val, mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩
    · intro i _
      change ψ (i • x) = ψ ((i : ZMod p) • x)
      rw [Nat.cast_smul_eq_nsmul]
  have he : proj (p := p) ψ x = 0 ↔ χ = 0 :=
    ((AddChar.zmodAddEquiv (n := p)).symm.map_eq_zero_iff)
  rw [← Complex.re_sum, h, AddChar.sum_eq_ite, ZMod.card]
  simp only [he]
  split <;> simp

private theorem orbit_second_moment (s : Finset ι) (a : ι → G) (ψ : AddChar G ℂ) :
    ∑ j ∈ range p, ‖∑ i ∈ s, ψ (j • a i)‖ ^ 2 =
    ∑ i ∈ s, ((s.filter fun k => proj (p := p) ψ (a k) = proj ψ (a i)).card : ℝ) * p := by
  have h (j : ℕ) := correlation s (fun i => j • a i) ψ 0
  simp only [AddChar.map_zero_eq_one, Complex.one_re, mul_one, add_zero, ← smul_sub] at h
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [orbit_sum (p := p), map_sub, sub_eq_zero, eq_comm (a := proj (p := p) ψ (a i)),
    ← sum_filter, sum_const, nsmul_eq_mul]

/-- Orthogonality over all scalar multiples bounds the sum over an initial segment
via Cauchy–Schwarz. The hypothesis controls all fibers, including the zero fiber. -/
theorem spectral_bound (s : Finset ι) (a : ι → G) (r : ℕ) (hrp : r ≤ p)
    (hf : ∀ f : G →ₗ[ZMod p] ZMod p, f ≠ 0 → ∀ b,
      (s.filter fun i => f (a i) = b).card * (16 * p) ≤ s.card * r)
    (ψ : AddChar G ℂ) (hψ : ψ ≠ 0) :
    4 * (∑ j ∈ range r, ∑ i ∈ s, (ψ (j • a i)).re) ≤ (r : ℝ) * s.card := by
  let S (j : ℕ) := ∑ i ∈ s, ψ (j • a i)
  have hM : 16 * (∑ j ∈ range r, ‖S j‖ ^ 2) ≤ (s.card : ℝ) * (s.card * (r : ℝ)) := by
    calc
      _ ≤ 16 * (∑ j ∈ range p, ‖S j‖ ^ 2) := by
        gcongr
      _ ≤ _ := by
        dsimp only [S]
        rw [orbit_second_moment, mul_sum]
        have h (i : ι) := hf _ (proj_ne_zero (p := p) hψ) (proj ψ (a i))
        simpa only [nsmul_eq_mul] using
          (sum_le_card_nsmul s
            (fun i => 16 * (((s.filter fun k => proj (p := p) ψ (a k) = proj ψ (a i)).card : ℝ)
              * p)) (s.card * (r : ℝ)) (fun i _ => by
                rw [mul_left_comm]
                exact_mod_cast h i))
  have hC : (∑ j ∈ range r, ‖S j‖) ^ 2 ≤
      (r : ℝ) * (∑ j ∈ range r, ‖S j‖ ^ 2) := by
    simpa using sum_mul_sq_le_sq_mul_sq (range r) (fun _ => (1 : ℝ)) (fun j => ‖S j‖)
  calc
    _ ≤ 4 * (∑ j ∈ range r, ‖S j‖) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun j _ => ?_
      rw [← Complex.re_sum]
      exact Complex.re_le_norm _
    _ ≤ _ := by
      have hsq : (4 * (∑ j ∈ range r, ‖S j‖)) ^ 2 ≤ ((r : ℝ) * s.card) ^ 2 := by
        linarith only [hC, mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg r : (0 : ℝ) ≤ _)]
      exact le_of_sq_le_sq hsq (by positivity)

end UniformCount.Expansion
