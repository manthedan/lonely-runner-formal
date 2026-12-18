module

public import UniformCount.CenterLevels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Three directions of pairwise determinant one. On the circle the
three gaps have combined length below one. At three heavy lines we
can instead round a point in three ways. -/

@[expose] public section
noncomputable section
namespace UniformCount.Center
open Finset
open Planar (Point)

private theorem arc (x : ℝ) {b : ℝ} (hb : b ≤ 1) (hb0 : 0 ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1-b ∧ ∃ i : ℤ, (i:ℝ) ≤ x+t ∧ x+t ≤ i+b ∧
      (t = 0 ∨ x+t = i) := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  by_cases h : x ≤ ⌊x⌋+b
  · exact ⟨0,le_rfl,by linarith,⌊x⌋,by linarith,by linarith,.inl rfl⟩
  exact ⟨⌊x⌋+1-x,by linarith,by linarith,⌊x⌋+1,by push_cast; linarith,
    by push_cast; linarith,.inr (by push_cast; ring)⟩

theorem circle (x y : ℝ) {A B C : ℝ} (ha : A ≤ 1) (hb : B ≤ 1) (hc : C ≤ 1)
    (hm : 2 < A+B+C) :
    ∃ (t : ℝ) (i j : ℤ), 0 ≤ t ∧ t ≤ C ∧ (i:ℝ) ≤ x+t ∧ x+t ≤ i+A ∧
      (j:ℝ) ≤ y+t ∧ y+t ≤ j+B := by
  obtain ⟨s,hs,hs',i,hi,hi',he⟩ := arc x ha (by linarith)
  obtain ⟨u,hu,hu',j,hj,hj',hu0⟩ := arc (y+s) hb (by linarith)
  rcases he with rfl|he
  · obtain ⟨t,ht,ht',k,hk,hk',_⟩ := arc (x+u) ha (by linarith)
    rcases hu0 with rfl|h
    · exact ⟨0,i,j,le_rfl,by linarith,hi,hi',by linarith,by linarith⟩
    exact ⟨u+t,k,j,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  exact ⟨s+u,i,j,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

variable {I G : Type} [Fintype I] [AddCommGroup G]
  {v : I → Point} {w : I → ℝ} {p q d : Point} {a : Vec}
  {χ : Point →+ G} {A : Finset G}

theorem Frame.diagonal (h : Frame p q) : Frame (p+q) q := by
  simp only [Frame,det,Prod.fst_add,Prod.snd_add] at *
  linarith

theorem Frame.triangle (h : Frame p q) (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    {x y z : ℝ} (hx : 2*|x| ≤ mass v w p) (hy : 2*|y| ≤ mass v w q)
    (hz : 2*|z| ≤ mass v w (p+q)) :
    Box v w (x • real p + y • real q + z • real (p+q)) := by
  apply ((h.segment hw hn hx).add (h.flip.segment hw hn hy) |>.add (h.diagonal.segment hw hn hz)).mono
  intro i
  have ne : ¬(det p (v i) = 0 ∧ det q (v i) = 0) := by
    rintro ⟨e,f⟩
    apply hn i
    rw [h.parallel e,det_swap,f,neg_zero,zero_smul]
  have eq : det (p+q) (v i) = det p (v i) + det q (v i) := by simp [det]; ring
  simp only [Pi.add_apply,part,eq]
  split_ifs <;> first | linarith [hw i] | exact (ne ⟨by omega,by omega⟩).elim

theorem Frame.triple_hit (h : Frame p q) (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hp : mass v w p ≤ 1) (hq : mass v w q ≤ 1) (hd : mass v w (p+q) ≤ 1)
    (hm : 2 < mass v w p + mass v w q + mass v w (p+q)) (a : Vec) :
    ∃ x, Hit v w a x := by
  obtain ⟨s,t,rfl⟩ := h.solve a
  let A := mass v w p
  let B := mass v w q
  let C := mass v w (p+q)
  obtain ⟨u,i,j,hu,hu',hi,hi',hj,hj'⟩ := circle (s+(A-C)/2) (t+(B-C)/2) hp hq hd hm
  have hh := h.triangle hw hn (x := (i:ℝ)-s-u+C/2) (y := (j:ℝ)-t-u+C/2) (z := u-C/2)
    (by change 2*|_| ≤ A; change _ ≤ _+A at hi'
        linarith [(abs_le.mpr ⟨by linarith,by linarith⟩ : |(i:ℝ)-s-u+C/2| ≤ A/2)])
    (by change 2*|_| ≤ B; change _ ≤ _+B at hj'
        linarith [(abs_le.mpr ⟨by linarith,by linarith⟩ : |(j:ℝ)-t-u+C/2| ≤ B/2)])
    (by change _ ≤ C at hu'
        change 2*|_| ≤ C
        linarith [(abs_le.mpr ⟨by linarith,by linarith⟩ : |u-C/2| ≤ C/2)])
  refine ⟨i • p+j • q,?_⟩
  unfold Hit; rw [map_add,real_mul,real_mul]
  rw [map_add] at hh
  convert hh using 1
  module

theorem Frame.three_hits (h : Frame p q) (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hp : 1 ≤ mass v w p) (hq : 1 ≤ mass v w q) (hd : 1 ≤ mass v w (p+q))
    (a : Vec) :
    ∃ x, Hit v w a x ∧ Hit v w a (x+(p+q)) ∧ (Hit v w a (x+p) ∨ Hit v w a (x+q)) := by
  obtain ⟨s,t,rfl⟩ := h.solve a
  have hs := Int.floor_le s
  have hs' := Int.lt_floor_add_one s
  have ht := Int.floor_le t
  have ht' := Int.lt_floor_add_one t
  let x := ⌊s⌋ • p + ⌊t⌋ • q
  have hit (b : Point) (u v' z : ℝ) (e : real b = u • real p + v' • real q)
      (hu : |u-s-z| ≤ 1/2) (hv : |v'-t-z| ≤ 1/2) (hz : |z| ≤ 1/2) :
      Hit v w (s • real p+t • real q) b := by
    have hh := h.triangle hw hn (x := u-s-z) (y := v'-t-z) (z := z)
      (by linarith) (by linarith) (by linarith)
    rw [map_add] at hh
    unfold Hit; rw [e]; convert hh using 1; module
  have ex : real x = (⌊s⌋:ℝ) • real p + (⌊t⌋:ℝ) • real q := by unfold x; rw [map_add,real_mul,real_mul]
  refine ⟨x,hit x _ _ (-1/2) ex ?_ ?_ ?_,
    hit _ (⌊s⌋+1) (⌊t⌋+1) (1/2) (by rw [map_add,ex,map_add]; module) ?_ ?_ ?_,?_⟩
  all_goals try exact abs_le.mpr ⟨by linarith,by linarith⟩
  rcases le_total (s-⌊s⌋) (t-⌊t⌋) with hl|hl
  · right
    apply hit _ ⌊s⌋ (⌊t⌋+1) (1/2-(s-⌊s⌋)) (by rw [map_add,ex]; module)
    all_goals exact abs_le.mpr ⟨by linarith,by linarith⟩
  left
  apply hit _ (⌊s⌋+1) ⌊t⌋ (1/2-(t-⌊t⌋)) (by rw [map_add,ex]; module)
  all_goals exact abs_le.mpr ⟨by linarith,by linarith⟩

end UniformCount.Center
