module

public import RankThree.BooleanCancellation
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod

/-! The point indicator in a vector space over a prime field. -/

public section
namespace RankThree.Reserve
open Finset Module

variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
  [Module (ZMod p) G] [Fintype G]

/-- Restrict a constant to the common zero set of the coordinate forms,
then shift. The degree bound uses the ambient rank. -/
theorem point_indicator (w : G) :
    ∃ f : G → ZMod p, DiffDegree (finrank (ZMod p) G * (p-1)) f ∧
      f w = 1 ∧ ∀ x, x ≠ w → f x = 0 := by
  classical
  let b := finBasis (ZMod p) G
  let l := fun i => (b.coord i).toAddMonoidHom
  have h := ((DiffDegree.const (A := G) 0 (1 : ZMod p)).restrict_zeros l univ).shift (-w)
  simp only [card_univ, Fintype.card_fin, add_zero] at h
  refine ⟨_, h, ?_, ?_⟩
  · simp
  · intro x hx
    apply ite_eq_right
    intro he
    apply hx
    apply b.ext_elem
    intro i
    have hh : b.coord i (x + -w) = 0 := he i (mem_univ _)
    simpa only [← sub_eq_add_neg, map_sub, sub_eq_zero, Basis.coord_apply] using hh

end RankThree.Reserve
