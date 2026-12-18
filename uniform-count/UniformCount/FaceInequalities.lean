module

public import UniformCount.FaceAxes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two summands of a forbidden diagonal lie on opposite sides
of the original diagonal. Otherwise one of them is cheap. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

namespace Panel
variable {A B C a b d e : ℝ}

def Fits (A B C a b : ℝ) := a < A+C ∧ b < B+C ∧ a-b < A ∧ b-a < B

def Small (A B C a b : ℝ) := Fits A B C a b ∧ a < 1 ∧ b < 1 ∧ a+b < 1+C

theorem counts (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Small A B C a b) :
    ∃ z, 0 ≤ z ∧ z < C ∧ z ≤ a ∧ z ≤ b ∧ a-z < A ∧ b-z < B ∧ a+b-z ≤ 1 := by
  obtain ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7⟩ := h
  obtain ⟨u,hu,hu'⟩ := exists_between (show max (max (a-A) (b-B)) (max 0 (a+b-1)) < C by
    simp only [max_lt_iff]; constructor <;> constructor <;> linarith)
  simp only [max_lt_iff] at hu
  refine ⟨min a (min b u),?_⟩
  rcases le_total a (min b u) with h|h
  · rw [min_eq_left h]
    obtain ⟨_,_⟩ := le_min_iff.mp h
    exact ⟨ha,by linarith,le_rfl,(le_min_iff.mp h).1,by linarith,by linarith,by linarith⟩
  rw [min_eq_right h]
  rcases le_total b u with e|e
  · rw [min_eq_left e] at h ⊢
    exact ⟨hb,by linarith,h,le_rfl,by linarith,by linarith,by linarith⟩
  rw [min_eq_right e] at h ⊢
  exact ⟨hu.2.1.le,hu',h,e,by linarith [hu.1.1],by linarith [hu.1.2],by linarith [hu.2.2]⟩

theorem sides (hA : 0 < A) (hB : 0 < B) (uA : A ≤ 1) (uB : B ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (fit : Fits A B C (a+d) (b+e)) (one : a+d < 1 ∨ b+e < 1)
    (hx : ¬Small A B C (a+d) (b+e))
    (hp : ¬Small A B C a b) (hq : ¬Small A B C d e) :
    (b < a ∧ d < e ∧ 1 < a+e) ∨ (e < d ∧ a < b ∧ 1 < d+b) := by
  obtain ⟨h1,h2,h3,h4⟩ := fit
  have total : 1+C ≤ a+d+(b+e) ∨ 1 ≤ a+d ∨ 1 ≤ b+e := by
    by_contra! h
    exact hx ⟨⟨h1,h2,h3,h4⟩,h.2.1,h.2.2,h.1⟩
  by_cases o : A ≤ a-b ∨ B ≤ e-d
  · left
    rcases o with h|h <;> refine ⟨by linarith,by linarith,?_⟩ <;>
      rcases total with h|h|h <;> linarith
  by_cases o' : B ≤ b-a ∨ A ≤ d-e
  · right
    rcases o' with h|h <;> refine ⟨by linarith,by linarith,?_⟩ <;>
      rcases total with h|h|h <;> linarith
  push Not at o o'
  have fp : Fits A B C a b := ⟨by linarith,by linarith,o.1,o'.1⟩
  have fq : Fits A B C d e := ⟨by linarith,by linarith,o'.2,o.2⟩
  have p : 1 ≤ a ∨ 1 ≤ b ∨ 1+C ≤ a+b := by
    by_contra! h; exact hp ⟨fp,h.1,h.2.1,h.2.2⟩
  have q : 1 ≤ d ∨ 1 ≤ e ∨ 1+C ≤ d+e := by
    by_contra! h; exact hq ⟨fq,h.1,h.2.1,h.2.2⟩
  exfalso
  rcases one with h|h <;> rcases p with g|g|g <;> rcases q with f|f|f <;> linarith

end Panel

variable {I : Type} [Fintype I] {y : I → XYZ} {w t : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}
  {i j k : I} {r s a b : ℝ} {x : XYZ}

theorem Axes.large (E : Axes y i j k r s) (H : Few y w c A) (hx : x ∈ (eval y).range)
    (hn : x ≠ 0) (he : FaceCoords y i j r s x a b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ¬Panel.Small (w i/r) (w j/s) (w k) a b := by
  classical
  intro small
  obtain ⟨z,hz⟩ := hx
  obtain ⟨d,pd,ld,da,db,le,le',cost⟩ := Panel.counts
    (div_pos (H.hw i).1 E.pr) (div_pos (H.hw j).1 E.ps) (H.hw k).1 ha hb small
  let t := tri i j k ((a-d)*r) ((b-d)*s) d
  have nn := tri_nonneg (i := i) (j := j) (k := k)
    (mul_nonneg (sub_nonneg.mpr da) E.pr.le) (mul_nonneg (sub_nonneg.mpr db) E.ps.le) pd
  have eq (l) : ∑ i, t i*y i l = (eval y z l:ℝ) := by
    unfold t; rw [tri_sum,hz,he,E.eq l]; ring
  apply H.no_cheap (t := t) (z := z)
  refine ⟨fun l => ⟨nn l,E.under (fun l => (H.hw l).1) ((lt_div_iff₀ E.pr).mp le)
    ((lt_div_iff₀ E.ps).mp le') ld _⟩,?_,?_,eq⟩
  · by_contra! h
    have zero l : t l = 0 := le_antisymm
      ((single_le_sum (fun m _ => nn m) (mem_univ l)).trans h) (nn l)
    apply hn
    funext l
    exact_mod_cast (show (x l:ℝ) = 0 by rw [← hz,← eq]; simp [zero])
  unfold t; rw [tri_total]
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr da) E.lr,
    mul_le_of_le_one_right (sub_nonneg.mpr db) E.ls]

end UniformCount.Columns
