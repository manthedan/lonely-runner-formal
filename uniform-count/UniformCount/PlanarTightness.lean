module

public import UniformCount.PlanarWidth
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Change basis on the entire model, including the incidences and
the contraction. Bound the discarded mass outside a fixed diamond. -/

public section
namespace UniformCount.Columns.PlanarModel
open Finset Row

variable {I P G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]
  {n q L : ℕ} {a : P → G} {ι : ZMod q →+ G} {π : G →+ Cube n}
  {A : Finset (ZMod q)} {S : Finset P} {F : Cube n →+ ZMod n × ZMod n}
  (M : PlanarModel I L a ι π A S F)

@[expose] def changeBasis (e : Width.Chart) : PlanarModel I L a ι π A S F where
  tag := M.tag
  v := e ∘ M.v
  inj := e.injective.comp M.inj
  K := M.K
  small := M.small
  χ := M.χ.comp e.symm.toAddMonoidHom
  image _ := M.image _
  positive := M.positive
  incidence T ht b hb := by
    obtain ⟨x,hx,hb'⟩ := M.incidence T ht b hb
    refine ⟨e x,?_,?_⟩
    · simp only [Function.comp_apply,← map_sum,hx,map_nsmul]
    simpa using hb'
  cancel T ht hz := by
    apply M.cancel T ht
    apply e.injective
    rw [map_sum,map_zero]
    exact hz
  zero p hp hz := M.zero p hp (e.injective (hz.trans (map_zero e).symm))
  line u := by
    obtain ⟨H,hH,hl⟩ := M.line (e.symm u)
    refine ⟨H,hH,fun p hp hv => hl _ hp ?_⟩
    obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨i,?_⟩
    rw [← map_zsmul,hi,Function.comp_apply,e.symm_apply_apply]
  box := by
    intro w t ht x hx hy
    exact M.box t ht (e.symm x)
      (Width.change_coordinates e M.v t x.1 x.2 hx hy (AddMonoidHom.fst _ _))
      (Width.change_coordinates e M.v t x.1 x.2 hx hy (AddMonoidHom.snd _ _))

theorem tail {C : ℝ} (hw : (∑ i, M.mass i *
    (|((M.v i).1 : ℝ)| + |((M.v i).2 : ℝ)|)) ≤ C) (R : ℕ) :
    (R:ℝ) * ∑ i ∈ univ.filter (fun i => R < (M.v i).1.natAbs + (M.v i).2.natAbs),
      M.mass i ≤ C := by
  rw [mul_sum]
  apply le_trans _ hw
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  have hi : 0 ≤ M.mass i := by unfold mass; positivity
  split
  next h =>
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hi
    have ha : (R:ℤ) ≤ ((M.v i).1.natAbs:ℤ) + (M.v i).2.natAbs := by exact_mod_cast h.le
    rw [Int.natCast_natAbs,Int.natCast_natAbs] at ha
    exact_mod_cast ha
  exact mul_nonneg hi (add_nonneg (abs_nonneg _) (abs_nonneg _))

end UniformCount.Columns.PlanarModel
