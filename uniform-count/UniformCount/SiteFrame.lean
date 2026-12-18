module

public import UniformCount.FourPoint
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Choose independent site differences, maximizing their number and
then minimizing the absolute determinant. Pad unused slots by arbitrary
vectors. The degree-one moment eliminates their coordinates. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}

namespace SiteFrame

abbrev Basis3 := Fin 3 → XYZ

def det (v : Basis3) := triple (v 0) (v 1) (v 2)

def dual (v : Basis3) : Basis3 :=
  ![normal (v 1) (v 2), normal (v 2) (v 0), normal (v 0) (v 1)]

def proj (v : Basis3) (i : Fin 3) : XYZ →+ ℤ where
  toFun x := ∑ l, dual v i l*x l
  map_zero' := by simp
  map_add' x y := by simp [mul_add,sum_add_distrib]

theorem proj_formula (v : Basis3) (i : Fin 3) (x : XYZ) :
    proj v i x = ∑ l, dual v i l*x l := rfl

theorem proj_det (v : Basis3) (i : Fin 3) (x : XYZ) :
    det (Function.update v i x) = proj v i x := by
  fin_cases i <;> simp [det,proj_formula,dual,triple_formula,normal,Fin.sum_univ_succ,
    Function.update] <;> ring

theorem proj_basis (v : Basis3) (i j : Fin 3) :
    proj v i (v j) = if i = j then det v else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [det,proj_formula,dual,triple_formula,normal,Fin.sum_univ_succ] <;> ring

theorem cramer (v : Basis3) (x : XYZ) :
    ∑ i, proj v i x • v i = det v • x := by
  funext l
  simp only [Pi.smul_apply]
  fin_cases l <;> simp [det,proj_formula,dual,triple_formula,normal,Fin.sum_univ_succ,
    zsmul_eq_mul] <;> ring

theorem minimal_frame (P : XYZ → Prop) :
    ∃ v : Basis3, det v ≠ 0 ∧
      ∀ i x, P x → proj v i x ≠ 0 → P (v i) ∧ (det v).natAbs ≤ (proj v i x).natAbs := by
  classical
  let U (v : Basis3) := univ.filter fun i => ¬P (v i)
  let e : Basis3 := fun i => Pi.single i 1
  have hex : ∃ n, ∃ v, det v ≠ 0 ∧ (U v).card = n := by
    exact ⟨_,e,by decide,rfl⟩
  obtain ⟨u,hu,hu'⟩ := Nat.find_spec hex
  have hex' : ∃ n, ∃ v, det v ≠ 0 ∧ (U v).card = Nat.find hex ∧ (det v).natAbs = n :=
    ⟨_,u,hu,hu',rfl⟩
  obtain ⟨v,hv,hv',hv''⟩ := Nat.find_spec hex'
  refine ⟨v,hv,fun i x hx hn => ?_⟩
  let u := Function.update v i x
  have hdet : det u ≠ 0 := by rwa [proj_det]
  have sub : U u ⊆ U v := by
    intro j hj
    by_cases eq : j = i
    · subst j; simp [U,u,hx] at hj
    simpa [U,u,Function.update_of_ne eq] using hj
  have count := Nat.find_min' hex ⟨u,hdet,rfl⟩
  have eq := eq_of_subset_of_card_le sub (by omega)
  refine ⟨by_contra fun h => ?_,?_⟩
  · have : i ∈ U u := by rw [eq]; simp [U,h]
    simp [U,u,hx] at this
  rw [hv'',← proj_det]
  exact Nat.find_min' hex' ⟨u,hdet,eq ▸ hv',rfl⟩

def Site (y : I → XYZ) (w : I → ℝ) (x : XYZ) :=
  ∃ t z, Witness y w t z ∧ eval y z = x

structure Best (y : I → XYZ) (w : I → ℝ) (x : XYZ) (v : Basis3) : Prop where
  ne : det v ≠ 0
  replace : ∀ i b, Site y w b → proj v i (b-x) ≠ 0 →
    Site y w (v i+x) ∧ (det v).natAbs ≤ (proj v i (b-x)).natAbs

theorem best (y : I → XYZ) (w : I → ℝ) (x : XYZ) : ∃ v, Best y w x v := by
  obtain ⟨v,hv,h⟩ := minimal_frame (fun b => Site y w (b+x))
  exact ⟨v,hv,fun i b hb => h i (b-x) (by simpa using hb)⟩

variable {v : Basis3} {x : XYZ}

theorem Best.filled (h : Best y w x v) (hm : 4 < ∑ m, w m) {i : Fin 3}
    (hi : proj v i x ≠ 0) : Site y w (v i+x) := by
  obtain ⟨t,z,ht,he⟩ := affine_moment y w hm (x := x) (dual v i) hi
  exact (h.replace i _ ⟨t,z,ht,rfl⟩ he).1

end SiteFrame

end UniformCount.Columns
