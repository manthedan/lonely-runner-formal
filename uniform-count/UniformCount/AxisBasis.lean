module

public import UniformCount.PrimeFace
public import UniformCount.CenterMarks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A basis of the generated lattice adapted to a specified ray. Choose
a positive determinant as small as possible, then reduce the three
Cramer numerators by integral column operations. -/

@[expose] public section
namespace UniformCount.Columns
open Finset SiteFrame

variable {I : Type} [Fintype I] {y : I → XYZ}

structure AxisBasis (y : I → XYZ) where
  b : Fin 3 → I → ℤ
  u : I → XYZ
  pos : 0 < det (eval y ∘ b)
  rep : ∀ i, ∑ j, u i j • eval y (b j) = y i

namespace AxisBasis

theorem extend (hr : ∃ i j k, triple (y i) (y j) (y k) ≠ 0)
    {z} (hz : eval y z ≠ 0) :
    ∃ a b, 0 < triple (eval y z) (eval y a) (eval y b) := by
  classical
  obtain ⟨i,j,k,h⟩ := hr
  let v : Basis3 := ![y i,y j,y k]
  have hd : det v ≠ 0 := h
  have ex : ∃ m, proj v m (eval y z) ≠ 0 := by
    by_contra! he
    apply hz
    funext l
    have eq := congrFun (cramer v (eval y z)) l
    simpa [he,zsmul_eq_mul,hd] using eq.symm
  obtain ⟨m,hm⟩ := ex
  have ex' : ∃ i j, triple (eval y z) (y i) (y j) ≠ 0 := by
    fin_cases m
    · exact ⟨j,k,by convert hm using 2; simp [proj_formula,v,dual,triple_formula,normal,Fin.sum_univ_succ]; ring⟩
    · exact ⟨k,i,by convert hm using 2; simp [proj_formula,v,dual,triple_formula,normal,Fin.sum_univ_succ]; ring⟩
    exact ⟨i,j,by convert hm using 2; simp [proj_formula,v,dual,triple_formula,normal,Fin.sum_univ_succ]; ring⟩
  obtain ⟨r,s,e⟩ := ex'
  have col (l) : eval y (Pi.single l 1) = y l := by simp [eval,Pi.single_apply]
  rcases lt_or_gt_of_ne e with e|e
  · exact ⟨Pi.single s 1,Pi.single r 1,by rw [col,col,triple_formula]; rw [triple_formula] at e; linarith⟩
  exact ⟨Pi.single r 1,Pi.single s 1,by rwa [col,col]⟩

theorem positive_basis {P : (I → ℤ) → Prop} {z} (hz : P z) (hne : eval y z ≠ 0)
    (hr : ∃ i j k, triple (y i) (y j) (y k) ≠ 0) :
    ∃ b : Fin 3 → I → ℤ, P (b 0) ∧ 0 < det (eval y ∘ b) ∧
      ∀ j x, (j = 0 → P x) → 0 < proj (eval y ∘ b) j (eval y x) →
        det (eval y ∘ b) ≤ proj (eval y ∘ b) j (eval y x) := by
  classical
  obtain ⟨a,c,h⟩ := extend hr hne
  have ex : ∃ n : ℕ, ∃ b : Fin 3 → I → ℤ, P (b 0) ∧ 0 < det (eval y ∘ b) ∧
      (det (eval y ∘ b)).toNat = n := ⟨_,![z,a,c],hz,h,rfl⟩
  obtain ⟨b,hp,hd,he⟩ := Nat.find_spec ex
  refine ⟨b,hp,hd,fun j x hx h => ?_⟩
  let d := Function.update b j x
  have eq : eval y ∘ d = Function.update (eval y ∘ b) j (eval y x) := by
    funext l
    by_cases e : l = j <;> simp [d,e]
  have hh : P (d 0) := by
    by_cases e : j = 0
    · simpa [d,e] using hx e
    simpa [d,Ne.symm e] using hp
  have he' : det (eval y ∘ d) = proj (eval y ∘ b) j (eval y x) := by rw [eq,proj_det]
  have := Nat.find_min' ex ⟨d,hh,he'.symm ▸ h,rfl⟩
  omega

theorem exists_basis {P : (I → ℤ) → Prop} {z} (hz : P z) (hne : eval y z ≠ 0)
    (hr : ∃ i j k, triple (y i) (y j) (y k) ≠ 0)
    (hs : ∀ a, P a → ∀ x (r : ℝ), 0 < r → r < 1 →
      (∀ l, (eval y x l:ℝ) = r*eval y a l) → P x) :
    ∃ B : AxisBasis y, P (B.b 0) := by
  classical
  obtain ⟨b,hb,hd,hmin⟩ := positive_basis hz hne hr
  let v := eval y ∘ b
  let D := det v
  have hD : 0 < D := hd
  let c (i j) := proj v j (y i)
  let u (i j) := c i j / D
  have rep (i) : ∑ j, u i j • v j = y i := by
    let x := Pi.single i (1:ℤ) - ∑ j, u i j • b j
    have ex : eval y x = y i - ∑ j, u i j • v j := by
      rw [show x = _ from rfl,map_sub,map_sum]
      simp only [map_zsmul,show eval y (Pi.single i 1) = y i by simp [eval,Pi.single_apply]]
      rfl
    have he (j) : proj v j (eval y x) = c i j % D := by
      rw [ex,map_sub,map_sum,Int.emod_def]
      simp only [map_zsmul,proj_basis,smul_ite,smul_zero,sum_ite_eq,mem_univ,ite_true]
      simp only [zsmul_eq_mul,Int.cast_id,c,u,D,mul_comm]
    have zero (j) (hj : j = 0 → P x) : proj v j (eval y x) = 0 := by
      by_contra h
      have hm := hmin j x hj ((he j).symm ▸ Int.emod_nonneg _ hD.ne' |>.lt_of_ne (Ne.symm h))
      change D ≤ proj v j (eval y x) at hm
      rw [he] at hm
      have := Int.emod_lt (c i j) hD.ne'
      omega
    have e : ∀ j, proj v j (eval y x) = 0 := by
      have hj := zero 1 (by simp)
      have hk := zero 2 (by simp)
      intro j
      by_cases hn : proj v 0 (eval y x) = 0
      · fin_cases j <;> assumption
      apply zero j
      intro _
      have hcr := cramer v (eval y x)
      simp [Fin.sum_univ_succ,hj,hk] at hcr
      have ht : 0 < proj v 0 (eval y x) ∧ proj v 0 (eval y x) < D := by
        rw [he] at hn ⊢
        have := Int.emod_nonneg (c i 0) hD.ne'
        have := Int.emod_lt (c i 0) hD.ne'
        omega
      have hp : (0:ℝ) < D := by exact_mod_cast hD
      apply hs _ hb _ ((proj v 0 (eval y x):ℝ)/D) (div_pos (by exact_mod_cast ht.1) hp)
        ((div_lt_one hp).mpr (by exact_mod_cast ht.2))
      intro l
      have eq : (proj v 0 (eval y x):ℝ)*eval y (b 0) l = D*(eval y x l:ℝ) := by
        exact_mod_cast (show proj v 0 (eval y x)*eval y (b 0) l = D*eval y x l from congrFun hcr l)
      field_simp
      linarith
    have eq := cramer v (eval y x)
    have hx : eval y x = 0 := by
      funext l
      simpa [e,zsmul_eq_mul,show det v ≠ 0 from hD.ne'] using congrFun eq.symm l
    rw [ex] at hx
    exact (sub_eq_zero.mp hx).symm
  exact ⟨⟨b,u,hd,rep⟩,hb⟩

end AxisBasis
end UniformCount.Columns
