module

public import UniformCount.DiagonalBox
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Lift the translated planar box into the odd coset at height two.
The two different marks obtained there contradict the unique odd
mark in the order-six pattern. -/

@[expose] public section
noncomputable section
namespace UniformCount.Columns
open Finset SiteFrame Center
open Planar (Point)

variable {a b r s x : Point} {u w : Seven} {ψ : XYZ →+ ZMod 6}

def offset (a b : Point) (w : Seven) : Vec :=
  (1-w 3) • real (a+b)+(1-w 5) • real (a-b)+real b

def lowerPart (f : Fin 5 → ℝ) : Vec := (2*f 0+f 2,2*f 1+f 2)

theorem lower_part {f : Fin 5 → ℝ}
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ widths w i) : FloorHit w (lowerPart f) := by
  refine ⟨2*f 0,2*f 1,f 2,?_,?_,h 2,rfl⟩
  · have he : 0 ≤ f 0 ∧ f 0 ≤ w 0/2 := h 0
    constructor <;> linarith
  have he : 0 ≤ f 1 ∧ f 1 ≤ w 1/2 := h 1
  constructor <;> linarith

theorem Slack.upper_part (S : Slack u w) (a b : Point) {f : Fin 5 → ℝ}
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ widths w i) :
    RoofHit a b w 2 (offset a b w+f 3 • real (a+b)+f 4 • real (a-b)) := by
  have he : 0 ≤ f 3 ∧ f 3 ≤ w 3+w 6-1 := h 3
  have hf : 0 ≤ f 4 ∧ f 4 ≤ w 4+w 5-1 := h 4
  refine ⟨w 3-f 3,1-w 5+f 4,w 5-f 4,1-w 3+f 3,?_,?_,?_,?_,by push_cast; ring,?_⟩
  · constructor <;> linarith [S.upper 6]
  · constructor <;> linarith [S.upper 5]
  · constructor <;> linarith [S.upper 4]
  · constructor <;> linarith [S.upper 3]
  unfold offset
  rw [map_add,map_sub]
  module

theorem Tilted.mix (T : Tilted a b r s) (f : Fin 5 → ℝ) :
    tiltReal (Center.mix (slants r s) f) =
      lowerPart f+f 3 • real (a+b)+f 4 • real (a-b) := by
  rw [Center.mix,sum_five,map_add,map_add,map_add,map_add]
  simp only [tilt_smul,tilt_real,slants,Matrix.cons_val,T.sum,T.diff]
  congr 2
  ext <;> simp [tilt,lowerPart] <;> ring

theorem Normal.incompatible (H : Normal a b u ψ band) : False := by
  obtain ⟨r,s,T⟩ := H.tilted
  obtain ⟨w,S⟩ := H.slack
  obtain ⟨d,hd⟩ := tilt_surj (offset a b w-real (1,0))
  have fixed {x} (h : Placed (slants r s) (widths w) d x) :
      ψ (level 2 (tilt x+(1,0))) = 3 := by
    obtain ⟨f,hf,he⟩ := h
    apply H.odd (tilt_odd x)
    apply H.slice S (lower_part hf) (S.upper_part a b hf) _ (level_ne (by decide) _)
    rw [map_add,← tilt_real,he,map_add,hd,T.mix]
    abel
  obtain ⟨x,y,hx,hy,ne⟩ := T.variation S H d
  have e := (fixed hx).trans (fixed hy).symm
  rw [level_mark ψ 2,level_mark ψ 2 (tilt y+(1,0)),map_add,map_add (side ψ) (tilt y)] at e
  exact ne (add_right_cancel (add_left_cancel e))

theorem critical_three : Critical 3 := by
  apply critical_three_of_full
  intro I _ y w q c A H
  obtain ⟨_,_,_,_,K⟩ := H.normal
  obtain ⟨_,G⟩ := K.six
  exact G.incompatible

end UniformCount.Columns
