module

public import UniformCount.FaceInequalities
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Choose the orientation of the two compressed rays. The original
diagonal is excluded because it has a supported representation. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {y : I → XYZ} {w : I → ℝ} {v : J → XYZ} {u : J → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {z : I → ℤ} {a b l : J}
  {i j k : I} {r s α β δ ε : ℝ}

structure Crossing (y : I → XYZ) (w : I → ℝ) (c : I → ZMod q) (A : Finset (ZMod q))
    (v : J → XYZ) (u : J → ℝ) (i j k : I) (a b l : J) (z : I → ℤ)
    (r s α β δ ε : ℝ) : Prop where
  D : Conflict y w c A v u {i,j,k} a b l z
  E : Axes y i j k r s
  p : FaceCoords y i j r s (v a) α β
  q' : FaceCoords y i j r s (v b) δ ε
  pb : 0 ≤ β
  pd : 0 ≤ δ
  h1 : β < α
  h2 : δ < ε
  wide : 1 < α+ε

namespace Conflict
variable (D : Conflict y w c A v u {i,j,k} a b l z) (E : Axes y i j k r s)
include D E

theorem different : v l ≠ y k := by
  intro h
  obtain ⟨t,ht⟩ := D.fits
  have val : Realizes y t (v l) := ⟨fun i => (ht.1 i).1,fun m => by rw [ht.2,D.eq]⟩
  have e : FaceCoords y i j r s (v l) 1 1 := fun m => by rw [h,E.eq m]; ring
  have eq := (E.split D.base.apart val (D.confined ht) e).1
  have pk : t k ≠ 0 := by
    intro h; rw [h,sub_zero,one_mul] at eq; linarith [E.cap D.base,(ht.1 i).2]
  have ez : eval y z = eval y (Pi.single k 1) := by rw [D.eq,h]; simp [eval,Pi.single_apply]
  apply D.bad
  rw [D.base.desc _ _ ez]
  have pos := (ht.1 k).1.lt_of_ne (Ne.symm pk)
  exact D.base.trap t _ ⟨fun i => ⟨(ht.1 i).1,fun _ => (ht.1 i).2,fun hi =>
    by simp [show i ≠ k by rintro rfl; contradiction]⟩,
    sum_pos' (fun i _ => (ht.1 i).1) ⟨k,mem_univ _,pos⟩,fun m => by rw [ht.2,ez]⟩

theorem box (h : FaceCoords y i j r s (v l) α β) :
    Panel.Fits (w i/r) (w j/s) (w k) α β ∧ (α < 1 ∨ β < 1) := by
  obtain ⟨t,ht⟩ := D.fits
  have H := D.base
  have val : Realizes y t (v l) := ⟨fun i => (ht.1 i).1,fun m => by rw [ht.2,D.eq]⟩
  have he := E.unique H.apart (fun m => ((E.coords (D.confined ht) val) m).symm.trans (h m))
  have ha := div_lt_div_of_pos_right (ht.1 i).2 E.pr
  have hb := div_lt_div_of_pos_right (ht.1 j).2 E.ps
  have li := div_le_one E.pr |>.mpr (E.cap H)
  have lj := div_le_one E.ps |>.mpr (E.swap.cap H)
  have cap : α < w i/r+w k ∧ β < w j/s+w k := by constructor <;> linarith [he.1,he.2,(ht.1 k).2]
  refine ⟨⟨cap.1,cap.2,by linarith [he.1,he.2,div_nonneg (ht.1 j).1 E.ps.le],
    by linarith [he.1,he.2,div_nonneg (ht.1 i).1 E.pr.le]⟩,?_⟩
  by_contra! hn
  have hx : v l-y k ∈ (eval y).range :=
    (eval y).range.sub_mem (D.comp.lat l) ⟨Pi.single k 1,by simp [eval,Pi.single_apply]⟩
  have he' : FaceCoords y i j r s (v l-y k) (α-1) (β-1) := by
    intro m; rw [Pi.sub_apply,Int.cast_sub,h m,E.eq m]; ring
  apply E.large H hx (sub_ne_zero.mpr (D.different E)) he' (by linarith) (by linarith)
  have pa := div_pos (H.hw i).1 E.pr
  have pb := div_pos (H.hw j).1 E.ps
  obtain ⟨c1,c2⟩ := cap
  have ck := H.hw k
  unfold Panel.Small Panel.Fits
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> linarith

theorem cross :
    ∃ a b α β δ ε, Crossing y w c A v u i j k a b l z r s α β δ ε := by
  have C := D.comp
  have H := D.base
  obtain ⟨α,β,pa,pb,hp⟩ := E.cone D.onlyA (C.hull a)
  obtain ⟨δ,ε,pd,pe,hq⟩ := E.cone D.onlyB (C.hull b)
  have hl : FaceCoords y i j r s (v l) (α+δ) (β+ε) := fun m => by
    rw [D.add,hp m,hq m]; ring
  obtain ⟨fit,one⟩ := D.box E hl
  have o := Panel.sides (div_pos (H.hw i).1 E.pr) (div_pos (H.hw j).1 E.ps)
    ((div_le_one E.pr).mpr (E.cap H)) ((div_le_one E.ps).mpr (E.swap.cap H))
    pa pb pd pe fit one
    (E.large H (C.lat l) (C.ne H l) hl (add_nonneg pa pd) (add_nonneg pb pe))
    (E.large H (C.lat a) (C.ne H a) hp pa pb) (E.large H (C.lat b) (C.ne H b) hq pd pe)
  rcases o with ⟨o1,o2,o3⟩|⟨o1,o2,o3⟩
  · exact ⟨a,b,α,β,δ,ε,D,E,hp,hq,pb,pd,o1,o2,o3⟩
  exact ⟨b,a,δ,ε,α,β,D.swap,E,hq,hp,pe,pa,o1,o2,o3⟩

end Conflict

namespace Crossing
variable (X : Crossing y w c A v u i j k a b l z r s α β δ ε)
include X

theorem swap : Crossing y w c A v u j i k b a l z s r ε δ β α := by
  have D := X.D.swap
  rw [show ({i,j,k} : Finset I) = {j,i,k} by rw [insert_comm]] at D
  exact ⟨D,X.E.swap,X.q'.swap,X.p.swap,X.pd,X.pb,X.h2,X.h1,by linarith [X.wide]⟩

theorem coords : FaceCoords y i j r s (v l) (α+δ) (β+ε) := fun m => by
  rw [X.D.add,X.p m,X.q' m]; ring

end Crossing
end UniformCount.Columns
