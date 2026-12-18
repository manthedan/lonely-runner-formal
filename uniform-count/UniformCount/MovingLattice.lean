module

public import UniformCount.WidthSlices
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Limits (8) for a lattice in its own integer coordinates. Neither
surjectivity of the character nor generation by the columns is needed.
A varying quotient and a varying allowed set are both permitted. -/

public section
namespace UniformCount.Width
open Finset

variable {I G : Type} [Fintype I] [AddCommGroup G] [Finite G]

theorem change_coordinates (e : Chart) (v : I → ℤ × ℤ) (t : I → ℝ)
    (i j : ℤ) (hi : dot t (fun k => (e (v k)).1) = i)
    (hj : dot t (fun k => (e (v k)).2) = j)
    (f : ℤ × ℤ →+ ℤ) :
    dot t (fun k => f (v k)) = (f (e.symm (i,j)) : ℝ) := by
  let a := f (e.symm (1,0))
  let b := f (e.symm (0,1))
  have eq (u : ℤ × ℤ) : (f (e.symm u) : ℝ) = (u.1:ℝ)*a+(u.2:ℝ)*b := by
    have he : u.1 • ((1,0) : ℤ × ℤ) + u.2 • ((0,1) : ℤ × ℤ) = u := by ext <;> simp
    conv_lhs => rw [← he,map_add,map_zsmul,map_zsmul,map_add,map_zsmul,map_zsmul]
    simp [a,b]
  have h (k) := eq (e (v k))
  simp only [AddEquiv.symm_apply_apply] at h
  rw [eq]
  simp only [dot,h,mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
  unfold dot at hi hj
  rw [hi,hj]

theorem normalize (v : I → ℤ × ℤ) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (χ : ℤ × ℤ →+ G) (A : Finset G) (h0 : 0 ∉ A)
    (σ : ℝ) (hσ : 0 < σ) (hs : σ < 1/2)
    (hoff : ∀ e : Chart, ∃ m : ℕ, A.card < m*addOrderOf (χ (e.symm (0,1))) ∧
      (m:ℝ) < (1-2*σ) * ∑ k ∈ univ.filter (fun k => (e (v k)).1 ≠ 0), w k)
    (ha : ∀ t : I → ℝ, (∀ i, σ/2*w i ≤ t i ∧ t i ≤ (1-σ/2)*w i) →
      ∀ u : ℤ × ℤ, dot t (fun k => (v k).1) = u.1 →
        dot t (fun k => (v k).2) = u.2 → χ u ∈ A) :
    ∃ e : Chart, σ * (∑ i, w i * (|((e (v i)).1 : ℝ)| + |((e (v i)).2 : ℝ)|)) ≤
      8*(A.card+1:ℝ) := by
  obtain ⟨e,hxy,hred⟩ := reduced v hw
  obtain ⟨m,hA,hoff⟩ := hoff e
  let x (k) := (e (v k)).1
  let y (k) := (e (v k)).2
  have hlevel : (m:ℝ) < (1-2*σ) * width w x := by
    apply hoff.trans_le
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    next h =>
      have hi : (1:ℝ) ≤ |(x i:ℝ)| := by
        exact_mod_cast (show 1 ≤ |x i| by exact Int.add_one_le_iff.mpr (abs_pos.mpr h))
      exact le_mul_of_one_le_right (hw i).le hi
    exact mul_nonneg (hw i).le (abs_nonneg _)
  have h := narrow hw hσ hs hxy hred _ (χ (e.symm (1,0))) A h0 m hlevel hA (by
    intro t ht i j hi hj
    have hv := ha t ht (e.symm (j,i))
      (change_coordinates e v t j i hj hi (AddMonoidHom.fst _ _))
      (change_coordinates e v t j i hj hi (AddMonoidHom.snd _ _))
    have he : (j,i) = i • ((0,1) : ℤ × ℤ) + j • ((1,0) : ℤ × ℤ) := by ext <;> simp
    rwa [he,map_add,map_zsmul,map_zsmul,map_add,map_zsmul,map_zsmul] at hv)
  refine ⟨e,?_⟩
  simp only [mul_add (w _),sum_add_distrib]
  change σ * (width w x + width w y) ≤ _
  change width w x ≤ width w y at hxy
  change σ * width w y ≤ _ at h
  linarith [mul_le_mul_of_nonneg_left hxy hσ.le]

end UniformCount.Width
