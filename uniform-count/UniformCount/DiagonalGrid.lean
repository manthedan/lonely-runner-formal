module

public import UniformCount.SixMarks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinates in the index-two lattice of even horizontal marks.
The two diagonals of the upper parallelogram form a basis there.
Neither one is parallel to a lower axis. -/

@[expose] public section
namespace UniformCount.Columns
open Planar (Point)
open Center (Vec real)

def tilt : Point →+ Point where
  toFun p := (p.1+p.2,p.1-p.2)
  map_zero' := by simp
  map_add' := by intros; ext <;> simp <;> ring

def tiltReal : Vec →+ Vec where
  toFun p := (p.1+p.2,p.1-p.2)
  map_zero' := by simp
  map_add' := by intros; ext <;> simp <;> ring

theorem tilt_smul (t : ℝ) (x : Vec) : tiltReal (t • x) = t • tiltReal x := by
  ext <;> simp [tiltReal] <;> ring

theorem tilt_real (p) : tiltReal (real p) = real (tilt p) := by
  ext <;> simp [tiltReal,tilt]

theorem tilt_surj (x) : ∃ r, tiltReal r = x := by
  refine ⟨((x.1+x.2)/2,(x.1-x.2)/2),?_⟩
  ext <;> simp [tiltReal] <;> ring

theorem tilt_even {p : Point} (h : (p.1:ZMod 2)+p.2 = 0) : ∃ x, tilt x = p := by
  have d : (2:ℤ) ∣ p.1+p.2 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (p.1+p.2) 2).mp (by push_cast; exact h)
    exact_mod_cast e
  obtain ⟨m,hm⟩ := d
  exact ⟨(m,p.1-m),by ext <;> simp [tilt]; omega⟩

theorem tilt_odd (p : Point) :
    (((tilt p+(1,0)).1:ℤ):ZMod 2)+((tilt p+(1,0)).2:ℤ) = 1 := by
  simp only [Prod.fst_add,Prod.snd_add,tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,add_zero]
  rw [← Int.cast_add,show p.1+p.2+1+(p.1-p.2) = 1+2*p.1 by ring]
  push_cast
  rw [show (2:ZMod 2) = 0 by decide,zero_mul,add_zero]

theorem tilt_independent {r b : Point} (h : Center.Frame (tilt r) b) :
    Center.det (1,1) r ≠ 0 ∧ Center.det (1,-1) r ≠ 0 := by
  have odd : ¬ (2:ℤ) ∣ Center.det (tilt r) b := by rw [h]; decide
  unfold Center.det at odd ⊢
  change ¬ (2:ℤ) ∣ (r.1+r.2)*b.2-(r.1-r.2)*b.1 at odd
  constructor
  · intro e
    have he : r.2 = r.1 := by simpa [sub_eq_zero] using e
    exact odd ⟨r.1*b.2,by rw [he]; ring⟩
  intro e
  have he : r.2 = -r.1 := by simp at e; omega
  exact odd ⟨-r.1*b.1,by rw [he]; ring⟩

structure Tilted (a b r s : Point) : Prop where
  sum : tilt r = a+b
  diff : tilt s = a-b
  frame : Center.Frame r s
  first : Center.det (1,1) r ≠ 0 ∧ Center.det (1,-1) r ≠ 0
  second : Center.det (1,1) s ≠ 0 ∧ Center.det (1,-1) s ≠ 0

variable {a b : Point} {u : Seven} {ψ : XYZ →+ ZMod 6}

theorem Normal.tilted (H : Normal a b u ψ band) : ∃ r s, Tilted a b r s := by
  obtain ⟨ha,hb,h⟩ := H.sides
  obtain ⟨r,hr⟩ := tilt_even (p := a+b) (by
    rw [← h,map_add,map_add,ha,hb]; decide)
  obtain ⟨s,hs⟩ := tilt_even (p := a-b) (by
    rw [← h,map_sub,map_sub,ha,hb,sub_self])
  have hd := H.frame
  unfold Center.Frame Center.det at hd
  refine ⟨r,s,hr,hs,?_,tilt_independent (b := b) ?_,tilt_independent (b := b) ?_⟩
  · have e : Center.det (tilt r) (tilt s) = -2*Center.det r s := by simp [Center.det,tilt]; ring
    rw [hr,hs] at e
    simp only [Center.det,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at e
    unfold Center.Frame Center.det
    linarith
  · rw [hr]; simp only [Center.Frame,Center.det,Prod.fst_add,Prod.snd_add]; linarith
  rw [hs]; simp only [Center.Frame,Center.det,Prod.fst_sub,Prod.snd_sub]; linarith

end UniformCount.Columns
