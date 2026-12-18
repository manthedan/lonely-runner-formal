module

public import UniformCount.LayerSquare
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The two edges at any corner of a layer generate the full horizontal
lattice. Hence the change of planar coordinates from one parallelogram
to the other has determinant of absolute value one. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Tetra SiteFrame
open Planar (Point)

variable {M : AddSubgroup XYZ} {V : Finset XYZ} {W : Width M V}
  {d : ℤ} {p x y z q : XYZ}

structure Patch (W : Width M V) (d : ℤ) (p x y q : XYZ) : Prop where
  base : p ∈ W.layer d
  side : x ∈ W.layer d
  other : y ∈ W.layer d
  apex : q ∈ V
  out : W.h q ≠ d
  xp : x ≠ p
  yp : y ≠ p
  xy : x ≠ y

theorem Width.patch (H : Bare M V) (hc : (W.layer d).card = 4) (hp : p ∈ W.layer d)
    (hq : q ∈ V) (hn : W.h q ≠ d) :
    ∃ x y, Patch W d p x y q ∧ W.layer d = {p,x,y,x+y-p} := by
  obtain ⟨x,y,hx,hy,hxy,e⟩ := W.square H hc hp hn
  exact ⟨x,y,⟨hp,by simp [e],by simp [e],hq,hn,hx,hy,hxy⟩,e⟩

namespace Patch
variable (P : Patch W d p x y q)
include P

theorem members (i) : ![x,y,q,p] i ∈ V := by
  fin_cases i
  · exact (W.mem_layer.mp P.side).1
  · exact (W.mem_layer.mp P.other).1
  · exact P.apex
  exact (W.mem_layer.mp P.base).1

theorem injective : Function.Injective ![x,y,q,p] := by
  have ne {s} (h : s ∈ W.layer d) : s ≠ q := fun e => P.out (e ▸ (W.mem_layer.mp h).2)
  exact inj_four P.xy (ne P.side) P.xp (ne P.other) P.yp (ne P.base).symm

theorem ne (H : Bare M V) : triple (x-p) (y-p) (q-p) ≠ 0 :=
  off_plane W.h (by rw [map_sub,(W.mem_layer.mp P.side).2,(W.mem_layer.mp P.base).2,sub_self])
    (by rw [map_sub,(W.mem_layer.mp P.other).2,(W.mem_layer.mp P.base).2,sub_self])
    (by rw [map_sub,(W.mem_layer.mp P.base).2]; exact sub_ne_zero.mpr P.out)
    (H.not_parallel P.members P.injective)

theorem generate (H : Bare M V) (hz : z ∈ M) (he : W.h z = 0) :
    ∃ a b : ℤ, z = a • (x-p)+b • (y-p) := by
  let v := Tetra.edges ![x,y,q,p]
  let D := det v
  have hd : D ≠ 0 := P.ne H
  let a := proj v 0 z
  let b := proj v 1 z
  let c := proj v 2 z
  have eq : a • (x-p)+b • (y-p)+c • (q-p) = D • z := by
    have e := cramer v z; rw [Fin.sum_univ_three] at e; exact e
  have hh := congrArg W.h eq
  simp only [map_add,map_zsmul,map_sub,(W.mem_layer.mp P.side).2,(W.mem_layer.mp P.other).2,
    (W.mem_layer.mp P.base).2,he,sub_self,mul_zero,zero_add,smul_eq_mul] at hh
  have hc := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr P.out)
  rw [hc,zero_smul,add_zero] at eq
  let t : Coeff := ![a,b,0,-a-b]
  have hm : t ∈ latticeGrid M ![x,y,q,p] |D| := by
    refine ⟨by simp [t,Fin.sum_univ_four],?_⟩
    have e : ∑ i, t i • ![x,y,q,p] i = D • z := by
      rw [Fin.sum_univ_four,← eq]
      simp only [t,Matrix.cons_val,zero_smul]
      module
    rcases le_total 0 D with h|h
    · exact ⟨z,hz,by rw [abs_of_nonneg h,e]⟩
    exact ⟨-z,neg_mem hz,by rw [abs_of_nonpos h,e,neg_smul,smul_neg,neg_neg]⟩
  have div := (balance_grid H P.members P.injective (abs_pos.mpr hd)).zero hm (i := 2)
    (show |D| ∣ (0:ℤ) from dvd_zero _)
  obtain ⟨m,em⟩ := (abs_dvd D a).mp (div 0)
  obtain ⟨n,en⟩ := (abs_dvd D b).mp (div 1)
  rw [em,en,mul_smul,mul_smul,← smul_add] at eq
  exact ⟨m,n,((smul_right_inj hd).mp eq).symm⟩

end Patch

def combine (x y : XYZ) : Point →+ XYZ where
  toFun u := u.1 • x+u.2 • y
  map_zero' := by simp
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel

theorem combine_val (x y : XYZ) (a : Point) :
    combine x y a = a.1 • x+a.2 • y := rfl

theorem combine_inj {u : XYZ} (hd : triple x y u ≠ 0) : Function.Injective (combine x y) := by
  let v : Basis3 := ![x,y,u]
  have h : det v ≠ 0 := hd
  intro a b e
  have eq : a.1 • v 0+a.2 • v 1 = b.1 • v 0+b.2 • v 1 := e
  apply Prod.ext
  · have ee := congrArg (proj v 0) eq
    simp only [map_add,map_zsmul,proj_basis,smul_eq_mul] at ee
    exact mul_right_cancel₀ h (by simpa using ee)
  have ee := congrArg (proj v 1) eq
  simp only [map_add,map_zsmul,proj_basis,smul_eq_mul] at ee
  exact mul_right_cancel₀ h (by simpa using ee)

theorem unimodular {a b : Point}
    (h : ∀ r : Point, ∃ m n : ℤ, r = m • a+n • b) : |Center.det a b| = 1 := by
  obtain ⟨i,j,e⟩ := h (1,0)
  obtain ⟨m,n,f⟩ := h (0,1)
  have eq : (i*n-j*m)*Center.det a b = 1 := by
    calc
      _ = Center.det (i • a+j • b) (m • a+n • b) := by simp [Center.det]; ring
      _ = 1 := by rw [← e,← f]; rfl
  have d := (eq ▸ dvd_mul_left (Center.det a b) (i*n-j*m) : Center.det a b ∣ 1)
  exact (abs_eq (by decide)).mpr (Int.isUnit_iff.mp (isUnit_of_dvd_one d))

end UniformCount.Columns
