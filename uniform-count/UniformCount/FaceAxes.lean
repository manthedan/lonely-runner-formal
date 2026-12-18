module

public import UniformCount.FaceComparison
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Coordinates on the original face, with its diagonal at (1,1).
Either orientation is allowed. Both unit axes are lattice vectors. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w t : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}
  {i j k : I} {r s : ℝ} {x : XYZ}

structure Axes (y : I → XYZ) (i j k : I) (r s : ℝ) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  pr : 0 < r
  ps : 0 < s
  lr : r ≤ 1
  ls : s ≤ 1
  gapr : r = 1 ∨ r ≤ 1/2
  gaps : s = 1 ∨ s ≤ 1/2
  eq : Coords y i j k r s
  left : ∃ a, ∀ l, (eval y a l:ℝ) = r*y i l
  right : ∃ b, ∀ l, (eval y b l:ℝ) = s*y j l

theorem Tight.axes (H : Tight y w c A) (h : Diagonal y i j k r) : Axes y i j k r 1 := by
  classical
  have gap : r = 1 ∨ r ≤ 1/2 := by
    rcases h.2.2.2.2.1.eq_or_lt with e|e
    · exact .inl e
    have hh := H.min_axis h 1 (-1) (by push_cast; linarith)
    push_cast at hh; exact .inr (by linarith)
  obtain ⟨ij,ik,jk,pr,lr,he⟩ := h
  refine ⟨ij,ik,jk,pr,one_pos,lr,le_rfl,gap,.inl rfl,he,
    ⟨Pi.single k 1-Pi.single j 1,fun l => ?_⟩,
    ⟨Pi.single j 1,fun l => by simp [eval_apply,Pi.single_apply,ite_mul]⟩⟩
  simp [eval_apply,Pi.single_apply,sub_mul,sum_sub_distrib,ite_mul,he l]

def FaceCoords (y : I → XYZ) (i j : I) (r s : ℝ) (x : XYZ) (a b : ℝ) :=
  ∀ m, (x m:ℝ) = a*(r*y i m)+b*(s*y j m)

omit [Fintype I] in
theorem FaceCoords.swap {a b} (h : FaceCoords y i j r s x a b) : FaceCoords y j i s r x b a :=
  fun l => by rw [h l,add_comm]

namespace Axes
variable (E : Axes y i j k r s)
include E

theorem swap : Axes y j i k s r :=
  ⟨E.ij.symm,E.jk,E.ik,E.ps,E.pr,E.ls,E.lr,E.gaps,E.gapr,fun m => by rw [E.eq m,add_comm],
    E.right,E.left⟩

theorem unique (ha : Apart y) {a b d e : ℝ}
    (he : ∀ m, a*(r*y i m)+b*(s*y j m) = d*(r*y i m)+e*(s*y j m)) :
    a = d ∧ b = e := by
  simp only [← mul_assoc] at he
  obtain ⟨h1,h2⟩ := two_unique (ha i j E.ij) he
  exact ⟨mul_right_cancel₀ E.pr.ne' h1,mul_right_cancel₀ E.ps.ne' h2⟩

theorem cap (H : Few y w c A) : w i ≤ r := by
  classical
  by_contra! e
  obtain ⟨z,hz⟩ := E.left
  apply H.no_cheap (t := Pi.single i r) (z := z)
  refine ⟨fun l => ?_,by simpa using E.pr,by simpa using E.lr,fun l => by
    simp [Pi.single_apply,ite_mul,hz]⟩
  by_cases h : l = i
  · subst l; simp [e,E.pr.le]
  simp [h,(H.hw l).1]

section
variable [DecidableEq I]

theorem sum (hc : Confined {i,j,k} t) (f : I → ℝ) :
    ∑ m, t m*f m = t i*f i + t j*f j + t k*f k := by
  rw [hc.sum,sum_insert (by simp [E.ij,E.ik]),sum_pair E.jk,add_assoc]

theorem coords (hc : Confined {i,j,k} t) (ht : Realizes y t x) :
    FaceCoords y i j r s x (t i/r+t k) (t j/s+t k) := by
  intro m
  rw [← ht.2,E.sum hc,E.eq m]
  have := E.pr; have := E.ps
  field_simp
  ring

theorem cone (ho : Only y {i,j,k} x) (hh : InHull y x) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ FaceCoords y i j r s x a b := by
  obtain ⟨t,ht,_⟩ := hh
  exact ⟨_,_,add_nonneg (div_nonneg (ht.1 _) E.pr.le) (ht.1 _),
    add_nonneg (div_nonneg (ht.1 _) E.ps.le) (ht.1 _),E.coords (ho t ht) ht⟩

theorem split (ha : Apart y) {a b : ℝ} (ht : Realizes y t x)
    (hc : Confined {i,j,k} t) (hx : FaceCoords y i j r s x a b) :
    t i = (a-t k)*r ∧ t j = (b-t k)*s := by
  obtain ⟨h1,h2⟩ := E.unique ha (fun l => ((E.coords hc ht) l).symm.trans (hx l))
  exact ⟨by rw [← h1,add_sub_cancel_right,div_mul_cancel₀ _ E.pr.ne'],
    by rw [← h2,add_sub_cancel_right,div_mul_cancel₀ _ E.ps.ne']⟩

theorem budget (ha : Apart y) {a b : ℝ} (ht : Realizes y t x)
    (hc : Confined {i,j,k} t) (hx : FaceCoords y i j r s x a b) :
    t k ≤ a ∧ t k ≤ b := by
  obtain ⟨h1,h2⟩ := E.split ha ht hc hx
  exact ⟨by nlinarith [ht.1 i,E.pr],by nlinarith [ht.1 j,E.ps]⟩

theorem at_tri {a b d : ℝ} :
    tri i j k a b d i = a ∧ tri i j k a b d j = b ∧ tri i j k a b d k = d := by
  simp [tri,E.ij,E.ik,E.jk,E.ij.symm,E.ik.symm,E.jk.symm]

theorem under (hw : ∀ l, 0 < w l) {a b d : ℝ}
    (ha : a < w i) (hb : b < w j) (hd : d < w k) : ∀ m, tri i j k a b d m < w m := by
  intro m
  obtain ⟨ei,ej,ek⟩ := E.at_tri (a := a) (b := b) (d := d)
  by_cases hi : m = i
  · rwa [hi,ei]
  by_cases hj : m = j
  · rwa [hj,ej]
  by_cases hk : m = k
  · rwa [hk,ek]
  simp [tri,hi,hj,hk,hw]

end
end Axes
end UniformCount.Columns
