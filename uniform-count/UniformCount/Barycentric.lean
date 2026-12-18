module

public import UniformCount.EmptyHull
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Integer numerators for the four affine coordinates of a point
in a tetrahedron. The denominator is the oriented determinant. -/

@[expose] public section
namespace UniformCount.Columns.Tetra
open Finset SiteFrame

abbrev Quad := Fin 4 → XYZ

def edges (v : Quad) : Basis3 := ![v 0-v 3,v 1-v 3,v 2-v 3]
def vol (v : Quad) := det (edges v)
def row (v : Quad) (i : Fin 4) : XYZ →+ ℤ :=
  ![proj (edges v) 0,proj (edges v) 1,proj (edges v) 2,
    -(proj (edges v) 0+proj (edges v) 1+proj (edges v) 2)] i

def num (v : Quad) (x : XYZ) (i : Fin 4) :=
  row v i (x-v 3) + if i = 3 then vol v else 0

variable {v : Quad} {M : AddSubgroup XYZ} {V : Finset XYZ}

theorem num_sum (v : Quad) (x : XYZ) : ∑ i, num v x i = vol v := by
  simp [num,row,Fin.sum_univ_succ]
  ring

theorem expansion (v : Quad) (x : XYZ) : ∑ i, num v x i • v i = vol v • x := by
  have e := cramer (edges v) (x-v 3)
  rw [Fin.sum_univ_three] at e
  apply sub_eq_zero.mp
  rw [Fin.sum_univ_four]
  simp only [show (0:Fin 4) ≠ 3 by decide,show (1:Fin 4) ≠ 3 by decide,show (2:Fin 4) ≠ 3 by decide,
    ↓reduceIte,add_zero,num,row,Matrix.cons_val,AddMonoidHom.neg_apply,AddMonoidHom.add_apply,vol,edges] at e ⊢
  convert sub_eq_zero.mpr e using 1
  module

theorem replace (v : Quad) (x : XYZ) (i) : vol (Function.update v i x) = num v x i := by
  fin_cases i <;> simp [num,row,vol,det,edges,proj_formula,dual,normal,triple_formula,
    Function.update,Fin.sum_univ_succ] <;> ring

theorem at_vertex (v : Quad) (i j) :
    num v (v i) j = if i = j then vol v else 0 := by
  have eq (k : Fin 3) (l : Fin 3) :
      proj (edges v) k (edges v l) = if k = l then vol v else 0 := proj_basis ..
  fin_cases i
  · fin_cases j <;> simp [num,row,show v 0-v 3 = edges v 0 from rfl,eq]
  · fin_cases j <;> simp [num,row,show v 1-v 3 = edges v 1 from rfl,eq]
  · fin_cases j <;> simp [num,row,show v 2-v 3 = edges v 2 from rfl,eq]
  fin_cases j <;> simp [num,row]

theorem injective (hv : vol v ≠ 0) : Function.Injective v := by
  intro i j he
  have h := at_vertex v i i
  rw [he,at_vertex] at h
  by_contra hn
  simp [Ne.symm hn,hv.symm] at h

theorem flip (v : Quad) : vol ![v 1,v 0,v 2,v 3] = -vol v := by
  simp [vol,det,edges,triple_formula]
  ring

structure Maximal (V : Finset XYZ) (v : Quad) : Prop where
  mem : ∀ i, v i ∈ V
  pos : 0 < vol v
  bound : ∀ u : Quad, (∀ i, u i ∈ V) → |vol u| ≤ vol v

theorem maximum (V : Finset XYZ) (u : Quad) (hu : ∀ i, u i ∈ V) (hn : vol u ≠ 0) :
    ∃ v, Maximal V v := by
  classical
  let s := Fintype.piFinset (fun _ : Fin 4 => V)
  obtain ⟨v,hv,hb⟩ := exists_max_image s (fun v => |vol v|)
    ⟨u,Fintype.mem_piFinset.mpr hu⟩
  have hp : 0 < |vol v| := (abs_pos.mpr hn).trans_le (hb u (Fintype.mem_piFinset.mpr hu))
  have mem := Fintype.mem_piFinset.mp hv
  rcases lt_or_gt_of_ne (abs_pos.mp hp) with h|h
  · refine ⟨![v 1,v 0,v 2,v 3],?_,by rw [flip]; exact neg_pos.mpr h,?_⟩
    · intro i; fin_cases i <;> simp [mem]
    intro w hw
    rw [flip,← abs_of_neg h]
    exact hb w (Fintype.mem_piFinset.mpr hw)
  exact ⟨v,mem,h,fun w hw => (hb w (Fintype.mem_piFinset.mpr hw)).trans_eq (abs_of_pos h)⟩

theorem Maximal.le (H : Maximal V v) {x} (hx : x ∈ V) (i) : |num v x i| ≤ vol v := by
  rw [← replace]
  apply H.bound
  intro j
  by_cases e : j = i <;> simp [e,hx,H.mem]

end UniformCount.Columns.Tetra
