module

public import UniformCount.SliceBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Assign total count one to each of two disjoint pairs of opposite
edges in the upper layer. This gives strips in both edge directions
through the central lattice point at height two. -/

@[expose] public section
noncomputable section
namespace UniformCount.Columns
open Finset SiteFrame
open Planar (Point)
open Center (Vec real)

variable {a b : Point} {u w : Seven} {q : ℕ} {χ : XYZ →+ ZMod q} {A : Finset (ZMod q)}

def spare (w : Seven) := w 3+w 4+w 5+w 6-3

namespace Slack
variable (S : Slack u w)
include S

theorem rem : 0 < spare w ∧ spare w < 1 := by
  unfold spare
  constructor <;> linarith [S.high,S.upper 3,S.upper 4,S.upper 5,S.upper 6]

theorem strip_a (a b : Point) {x : ℝ} (hl : 2-w 3-w 5 ≤ x) (hu : x ≤ w 4+w 6) :
    RoofHit a b w 2 (x • real a+real b) := by
  let t := max (1-w 3) (x-w 6)
  have h1 : 1-w 3 ≤ t := le_max_left ..
  have h2 : x-w 6 ≤ t := le_max_right ..
  have h3 : t ≤ w 4 := max_le (by linarith [S.pair 3 4 (by decide)]) (by linarith)
  have h4 : t ≤ x+w 5-1 := max_le (by linarith) (by linarith [S.pair 5 6 (by decide)])
  refine ⟨1-t,t,1-(x-t),x-t,?_,?_,?_,?_,by push_cast; ring,?_⟩
  · constructor <;> linarith [S.upper 4]
  · constructor <;> linarith [S.upper 3]
  · constructor <;> linarith [S.upper 6]
  · constructor <;> linarith [S.upper 5]
  module

theorem strip_b (a b : Point) {x : ℝ} (hl : 2-w 3-w 4 ≤ x) (hu : x ≤ w 5+w 6) :
    RoofHit a b w 2 (x • real b+real a) := by
  let t := max (1-w 3) (x-w 6)
  have h1 : 1-w 3 ≤ t := le_max_left ..
  have h2 : x-w 6 ≤ t := le_max_right ..
  have h3 : t ≤ w 5 := max_le (by linarith [S.pair 3 5 (by decide)]) (by linarith)
  have h4 : t ≤ x+w 4-1 := max_le (by linarith) (by linarith [S.pair 4 6 (by decide)])
  refine ⟨1-t,1-(x-t),t,x-t,?_,?_,?_,?_,by push_cast; ring,?_⟩
  · constructor <;> linarith [S.upper 5]
  · constructor <;> linarith [S.upper 6]
  · constructor <;> linarith [S.upper 3]
  · constructor <;> linarith [S.upper 4]
  module

theorem strips (a b : Point) (p : Point) (h : p = a ∨ p = b) :
    ∃ r : Vec, ∀ x : ℝ, 0 ≤ x → x ≤ spare w+1 → RoofHit a b w 2 (r+x • real p) := by
  rcases h with rfl|rfl
  · refine ⟨(2-w 3-w 5) • real p+real b,fun x hx he => ?_⟩
    rw [show (2-w 3-w 5) • real p+real b+x • real p =
      (2-w 3-w 5+x) • real p+real b by module]
    apply S.strip_a
    · linarith
    unfold spare at he; linarith
  refine ⟨(2-w 3-w 4) • real p+real a,fun x hx he => ?_⟩
  rw [show (2-w 3-w 4) • real p+real a+x • real p =
    (2-w 3-w 4+x) • real p+real a by module]
  apply S.strip_b
  · linarith
  unfold spare at he; linarith

theorem center (a b : Point) : RoofHit a b w 2 (real (a+b)) := by
  rw [map_add,← one_smul ℝ (real a)]
  exact S.strip_a _ _ (by linarith [S.pair 3 5 (by decide)]) (S.pair 4 6 (by decide)).le

end Slack

theorem Normal.middle (H : Normal a b u χ A) (S : Slack u w) :
    Site (columns a b) u (level 2 (a+b)) ∧ Site (columns a b) u (level 2 (a+b+(1,1))) :=
  ⟨H.slice S S.floor_zero (S.center a b) (by simp) (level_ne (by decide) _),
    H.slice S S.floor_diag (S.center a b) (by rw [map_add,add_comm]) (level_ne (by decide) _)⟩

end UniformCount.Columns
