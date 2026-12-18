module

public import UniformCount.CenterOpen
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! A translated planar box of mass above three has two distinct
marks if the only possible line of mass above one has a marked
direction. The constant, if zero, can be translated away from zero. -/

@[expose] public section
noncomputable section
namespace UniformCount.Center
open Finset
open Planar (Point)

variable {I G : Type} [Fintype I] [AddCommGroup G] [Finite G]
  {v : I → Point} {w : I → ℝ} {χ : Point →+ G} {p : Point} {a : Vec}

def Placed (v : I → Point) (w : I → ℝ) (a : Vec) (x : Point) : Prop :=
  ∃ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧ real x = a+mix v t

theorem Hit.placed {x} (h : Hit v w (a+mix v (fun i => w i/2)) x) :
    Placed v w a x := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨fun i => t i+w i/2,fun i => ?_,?_⟩
  · constructor <;> linarith [ht i,le_abs_self (t i),neg_le_abs (t i)]
  rw [show mix v (fun i => t i+w i/2) = mix v t+mix v (fun i => w i/2) by
    simp only [mix,add_smul,sum_add_distrib],he]
  abel

theorem placed_cover (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hm : 2 < ∑ i, w i) (hc : Cap v w 1) (a : Vec) : ∃ x, Placed v w a x := by
  obtain ⟨x,hx⟩ := cover hw hn hm hc (a+mix v (fun i => w i/2))
  exact ⟨x,hx.placed⟩

theorem varies (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hm : 3 < ∑ i, w i) (hc : Cap v w 2) (hp : χ p ≠ 0)
    (hl : ∀ r s, Frame r s → 1 < mass v w r → det r p = 0) (a : Vec) :
    ∃ x y, Placed v w a x ∧ Placed v w a y ∧ χ x ≠ χ y := by
  classical
  by_contra! h
  let b := a+mix v (fun i => w i/2)
  obtain ⟨x,hx⟩ := cover_three hw hn hm hc b
  obtain ⟨z,hz⟩ : ∃ z, χ x+χ z ≠ 0 := by
    by_cases e : χ x = 0
    · exact ⟨p,by simpa [e] using hp⟩
    exact ⟨0,by simpa using e⟩
  have ha : Holds v w (b+real z) χ {χ x+χ z} := by
    intro y hy
    have he : Hit v w b (y-z) := by
      unfold Hit; rw [map_sub,sub_right_comm,sub_sub]; exact hy
    have eq := h _ _ he.placed hx.placed
    rw [map_sub] at eq
    exact mem_singleton.mpr (sub_eq_iff_eq_add.mp eq)
  by_cases light : Cap v w 1
  · exact one hw hn light hm ha (by simp [Ne.symm hz]) (by simp)
  unfold Cap at light; push Not at light
  obtain ⟨r,s,f,hr⟩ := light
  have par := hl r s f hr
  have hp' : p ≠ 0 := fun h => hp (by rw [h,map_zero])
  have cap := f.trim_cap hw hn hc hr (fun t u g ht => by
    have h := hl t u g ht
    rw [f.parallel par,det_mul] at h
    have ne : det p s ≠ 0 := fun e => hp' (by rw [f.parallel par,e,zero_smul])
    rw [det_swap]; exact neg_eq_zero.mpr ((mul_eq_zero.mp h).resolve_left ne))
  have step := f.trim_step hw hn hr
  obtain ⟨c,hc'⟩ := step.shift ha
  obtain ⟨y,hy⟩ := cover step.left hn (by linarith [step.total]) cap c
  have hh := (mem_singleton.mp (hc' y hy).2).trans (mem_singleton.mp (hc' y hy).1).symm
  have he : χ r = 0 := by simpa using hh
  exact hp (by rw [f.parallel par,map_zsmul,he,smul_zero])

end UniformCount.Center
