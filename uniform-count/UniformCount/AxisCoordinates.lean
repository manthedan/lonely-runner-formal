module

public import UniformCount.AxisBasis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Projecting to the last two coordinates of an adapted lattice basis.
The components of all counts, whether integral or real, transform by
the same formulas. -/

@[expose] public section
namespace UniformCount.Columns.AxisBasis
open Finset SiteFrame
open Planar (Point)

variable {I G : Type} [Fintype I] [AddCommGroup G] {y : I → XYZ}
  (B : AxisBasis y)

def basis : Basis3 := eval y ∘ B.b
def e := B.b 0
def v (i : I) : Point := (B.u i 1,B.u i 2)

theorem ne : det B.basis ≠ 0 := B.pos.ne'

theorem formula (i) (l) : (y i l:ℝ) =
    B.u i 0*(B.basis 0 l:ℝ)+B.u i 1*(B.basis 1 l:ℝ)+B.u i 2*(B.basis 2 l:ℝ) := by
  have he := congrFun (B.rep i) l
  simp [Fin.sum_univ_succ,zsmul_eq_mul,← add_assoc] at he
  exact_mod_cast he.symm

theorem dual_eq (i j) : proj B.basis j (y i) = B.u i j * det B.basis := by
  rw [← B.rep i]
  change proj B.basis j (∑ k, B.u i k • B.basis k) = _
  simp only [map_sum,map_zsmul,proj_basis,smul_ite,smul_zero,sum_ite_eq,mem_univ,ite_true]
  rfl

theorem proj_eval (z) (j) : proj B.basis j (eval y z) = eval B.u z j * det B.basis := by
  rw [eval_apply]
  change proj B.basis j (∑ i, z i • y i) = _
  rw [map_sum,sum_mul]
  exact sum_congr rfl fun i _ => by rw [map_zsmul,B.dual_eq,zsmul_eq_mul,Int.cast_id,mul_assoc]

theorem inv (j k) : eval B.u (B.b k) j = if j = k then 1 else 0 := by
  apply mul_right_cancel₀ B.ne
  rw [← B.proj_eval]
  change proj B.basis j (B.basis k) = _
  rw [proj_basis]; split <;> simp

theorem coord {t : I → ℝ} {z : I → ℤ}
    (h : ∀ l, ∑ i, t i*y i l = (eval y z l:ℝ)) (j) :
    ∑ i, t i*B.u i j = (eval B.u z j:ℝ) := by
  have eq : (∑ i, t i*proj B.basis j (y i)) = (proj B.basis j (eval y z):ℝ) := by
    simp only [proj_formula,Int.cast_sum,Int.cast_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => by simp_rw [mul_left_comm (t _),← mul_sum,h]
  simp only [B.dual_eq,B.proj_eval,Int.cast_mul,← mul_assoc,← sum_mul] at eq
  exact mul_right_cancel₀ (by exact_mod_cast B.ne : (det B.basis:ℝ) ≠ 0) eq

theorem law (j) : Respects y (fun i => (B.u i j:ℝ)) := fun t ht => by
  simpa using B.coord (t := t) (z := 0) (by simpa using ht) j

def plane (p : Point) := Center.line B.v p

@[simp] theorem mem_plane (p : Point) (i : I) : i ∈ B.plane p ↔ Center.det p (B.v i) = 0 :=
  by simp [plane,Center.line]

theorem flat (ha : Apart y) {p : Point} (hp : p ≠ 0) : Flat y (B.plane p) := by
  let F i := (p.1:ℝ)*B.u i 2-p.2*(B.u i 1:ℝ)
  have hf : Respects y F := by
    intro t ht
    simp only [F,mul_sub,mul_left_comm (t _) (p.1:ℝ),mul_left_comm (t _) (p.2:ℝ),
      sum_sub_distrib,← mul_sum,B.law 1 t ht,B.law 2 t ht,mul_zero,sub_self]
  have hn : F ≠ 0 := by
    intro he
    have eq (k) : (p.1:ℝ)*eval B.u (B.b k) 2-p.2*(eval B.u (B.b k) 1:ℝ) = 0 := by
      have hh : ∑ i, (B.b k i:ℝ)*F i = 0 := by simp [he]
      simp only [F,mul_sub,mul_left_comm (B.b k _ : ℝ) (p.1:ℝ),
        mul_left_comm (B.b k _ : ℝ) (p.2:ℝ),sum_sub_distrib,← mul_sum] at hh
      simpa only [eval_apply,Int.cast_sum,Int.cast_mul] using hh
    exact hp (Prod.ext (by simpa [B.inv] using eq 2) (by simpa [B.inv] using eq 1))
  exact hf.flat hn ha fun i => by rw [mem_plane]; unfold F; exact_mod_cast Iff.rfl

theorem collinear {i} (hi : B.v i = 0) : y i = B.u i 0 • eval y B.e := by
  have h1 : B.u i 1 = 0 := congrArg Prod.fst hi
  have h2 : B.u i 2 = 0 := congrArg Prod.snd hi
  rw [← B.rep i]
  simp [Fin.sum_univ_succ,h1,h2,e]

theorem axis_ne {i} (hi : B.v i = 0) (hy : y i ≠ 0) : B.u i 0 ≠ 0 :=
  fun h => hy (by rw [B.collinear hi,h,zero_smul])

def back (x : Point) := x.1 • B.b 1+x.2 • B.b 2

def mark (c : I → G) : Point →+ G where
  toFun x := eval c (B.back x)
  map_zero' := by simp [back]
  map_add' := by intros; simp only [back,Prod.fst_add,Prod.snd_add,add_smul,map_add]; abel

theorem mark_eval (c : I → G) (x : Point) :
    B.mark c x = x.1 • eval c (B.b 1)+x.2 • eval c (B.b 2) := by
  change eval c (B.back x) = _
  rw [back,map_add,map_zsmul,map_zsmul]

theorem mark_col {c : I → G} (desc : ∀ z b, eval y z = eval y b → eval c z = eval c b)
    (hz : eval c B.e = 0) (i) : B.mark c (B.v i) = c i := by
  classical
  have eq : eval y (∑ j, B.u i j • B.b j) = eval y (Pi.single i 1) := by
    rw [map_sum]; simp only [map_zsmul,B.rep]; simp [eval,Pi.single_apply]
  have h0 : eval c (B.b 0) = 0 := hz
  have hh := desc _ _ eq
  rw [map_sum,show eval c (Pi.single i 1) = c i by simp [eval,Pi.single_apply]] at hh
  rw [B.mark_eval]
  simp only [map_zsmul] at hh
  simpa [Fin.sum_univ_succ,h0,v] using hh

theorem integral {t : I → ℝ} {x : Point} {m : ℤ}
    (hx : Center.mix B.v t = Center.real x)
    (hm : ∑ i, t i*B.u i 0 = (m:ℝ)) (l) :
    ∑ i, t i*y i l = (eval y (m • B.e+B.back x) l:ℝ) := by
  have hx1 : ∑ i, t i*B.u i 1 = (x.1:ℝ) := by
    simpa [Center.mix,v,Prod.fst_sum] using congrArg Prod.fst hx
  have hx2 : ∑ i, t i*B.u i 2 = (x.2:ℝ) := by
    simpa [Center.mix,v,Prod.snd_sum] using congrArg Prod.snd hx
  simp_rw [B.formula _ l,mul_add,← mul_assoc,sum_add_distrib,← sum_mul,hm,hx1,hx2]
  simp only [back,map_add,map_zsmul]
  simp [e,basis,zsmul_eq_mul,add_assoc]

end UniformCount.Columns.AxisBasis
