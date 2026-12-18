module

public import UniformCount.FaceIntegral
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! In the remaining alignment the diagonal has vertical coordinate
β+ε. The vertical ray step costs εs. The original face has weight at
most two, which already excludes this case at three allowed marks. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {y : I → XYZ} {w t : I → ℝ} {v : J → XYZ} {u : J → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {z : I → ℤ} {a b l : J}
  {i j k : I} {r s β ε : ℝ}

namespace Aligned
variable (L : Aligned y w c A v u i j k a b l z r s β ε)
include L

theorem pe : 0 < ε := L.X.h2

theorem height : β+ε < 1 := by linarith [L.pe,L.gap]

theorem endpt : FaceCoords y i j r s (v l) 1 (β+ε) := by simpa only [add_zero] using L.X.coords

theorem vertical (m) : (v b m:ℝ) = ε*s*y j m := by rw [L.X.q' m]; ring

theorem short : w j ≤ ε*s := by
  have E := L.X.E
  have H := L.X.D.base
  have ps := mul_pos L.pe E.ps
  obtain ⟨d,hd⟩ := L.X.D.comp.lat b
  by_contra! h
  apply H.no_cheap (t := Pi.single j (ε*s)) (z := d)
  refine ⟨fun m => ?_,by simpa using ps,by simpa using (h.trans (H.hw j).2).le,
    fun m => by rw [hd,L.vertical]; simp [Pi.single_apply,ite_mul]⟩
  by_cases e : m = j
  · subst m; simp [ps.le,h]
  simp [e,(H.hw m).1]

theorem split (ht : Lift y w t z) :
    t i = (1-t k)*r ∧ t j = (β+ε-t k)*s ∧ β < t k ∧ t k ≤ β+ε := by
  have E := L.X.E
  have D := L.X.D
  have val : Realizes y t (v l) := ⟨fun i => (ht.1 i).1,fun m => by rw [ht.2,D.eq]⟩
  have eq := E.split D.base.apart val (D.confined ht) L.endpt
  have le := E.budget D.base.apart val (D.confined ht) L.endpt
  exact ⟨eq.1,eq.2,by nlinarith [L.short,(ht.1 j).2,E.ps,eq.2],le.2⟩

theorem horizontal : r = 1 := by
  have D := L.X.D
  have E := L.X.E
  obtain ⟨t,ht⟩ := D.fits
  obtain ⟨ti,tj,lo,hi⟩ := L.split ht
  rcases E.gapr with h|h
  · exact h
  exfalso
  have pi : 0 < t i := ti.symm ▸ mul_pos (by linarith [L.height]) E.pr
  apply D.base.no_cheap (t := t) (z := z)
  refine ⟨ht.1,sum_pos' (fun i _ => (ht.1 i).1) ⟨i,mem_univ _,pi⟩,?_,ht.2⟩
  have sum : ∑ m, t m = t i+t j+t k := by simpa using E.sum (D.confined ht) (fun _ => 1)
  rw [sum]
  linarith [L.gap,mul_le_mul_of_nonneg_left h (show 0 ≤ 1-t k by linarith [L.height]),
    mul_le_of_le_one_right (sub_nonneg.mpr hi) E.ls]

theorem ceiling : w k ≤ β+ε := by
  have D := L.X.D
  have E := L.X.E
  obtain ⟨t,ht⟩ := D.fits
  obtain ⟨ti,tj,_,hi⟩ := L.split ht
  rw [L.horizontal,mul_one] at ti
  by_contra! h
  have pos := add_pos_of_nonneg_of_pos L.X.pb L.pe
  have fit := E.under (fun m => (D.base.hw m).1)
    (by linarith [(ht.1 i).2] : 1-(β+ε) < w i) (D.base.hw j).1 h
  apply D.base.no_cheap (t := tri i j k (1-(β+ε)) 0 (β+ε)) (z := z)
  refine ⟨fun m => ⟨tri_nonneg (sub_nonneg.mpr L.height.le) le_rfl pos.le m,fit m⟩,
    by rw [tri_total]; linarith,by rw [tri_total]; linarith,fun m => ?_⟩
  rw [tri_sum,D.eq,L.endpt m,E.eq m,L.horizontal]; ring

theorem light : w i+w j+w k ≤ 2 := by
  linarith [(L.X.D.base.hw i).2,L.gap,L.short,L.ceiling,mul_le_of_le_one_right L.pe.le L.X.E.ls]

theorem size : 6 < ∑ m, u m → False := by
  classical
  intro hm
  have D := L.X.D
  have C := D.comp
  let T : Finset J := {a,b,l}
  have three : T.card = 3 := by simp [T,D.diag.1,D.diag.2.1,D.diag.2.2.1]
  have le := C.charge {i,j,k} T (by
    intro j hj
    simp only [T,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact D.onlyA
    · exact D.onlyB
    exact D.onlyL)
  rw [sum_insert (show i ∉ ({j,k} : Finset I) by simp [L.X.E.ij,L.X.E.ik]),sum_pair L.X.E.jk] at le
  have cap : (Tᶜ.card:ℝ) ≤ 4 := by
    exact_mod_cast (show Tᶜ.card ≤ 4 by rw [card_compl,three]; have := C.seven D.base; omega)
  have out : ∑ m ∈ Tᶜ, u m ≤ (Tᶜ.card:ℝ) :=
    (sum_le_sum (s := Tᶜ) fun m _ => (C.wt m).2.le).trans (by simp)
  linarith [sum_add_sum_compl T u,L.light]

end Aligned

theorem Conflict.small {S : Finset I} (D : Conflict y w c A v u S a b l z)
    (hm : 3+(A.card:ℝ) < ∑ j, u j) : A.card = 2 := by
  classical
  rcases D.base.few with h|h
  · exact h
  norm_num [h] at hm
  obtain ⟨i,j,k,r,hd,rfl⟩ := D.triangle
  obtain ⟨a,b,α,β,δ,ε,X⟩ := D.cross (D.base.axes hd)
  exfalso
  exact X.cases.elim (fun L => L.size hm) (fun L => L.size hm)

end UniformCount.Columns
