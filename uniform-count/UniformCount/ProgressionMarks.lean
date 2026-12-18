module

public import UniformCount.EdgeMarks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! The lower diagonal has nonzero mark. If all horizontal marks
were killed by two, the lower diagonal and the two middle sites would
exhaust the allowed set. A height-one site then forces two distinct
nonzero involutions in a cyclic group. -/

@[expose] public section
namespace UniformCount.Columns
open Finset
open Planar (Point)

variable {a b : Point} {u : Seven} {q : ℕ} {χ : XYZ →+ ZMod q} {A : Finset (ZMod q)}

theorem involution_unique [NeZero q] {x y : ZMod q} (hx : x ≠ 0) (hy : y ≠ 0)
    (ex : x+x = 0) (ey : y+y = 0) : x = y := by
  let : NeZero x := ⟨hx⟩
  let : NeZero y := ⟨hy⟩
  have h := ZMod.val_neg_of_ne_zero x
  have e := ZMod.val_neg_of_ne_zero y
  rw [neg_eq_of_add_eq_zero_left ex] at h
  rw [neg_eq_of_add_eq_zero_left ey] at e
  exact ZMod.val_injective q (by omega)

namespace Normal
variable (H : Normal a b u χ A)
include H

theorem values : side χ (1,1) ∈ A ∧ χ (level 2 (a+b)) ∈ A ∧
    χ (level 2 (a+b))+side χ (1,1) ∈ A ∧ ∃ x, χ (level 1 x) ∈ A := by
  obtain ⟨w,S⟩ := H.slack
  obtain ⟨x,hx⟩ := H.first S
  have e := H.mark (H.middle S).2
  rw [level_add,map_add] at e
  exact ⟨H.mark (H.bottom S),H.mark (H.middle S).1,e,x,H.mark hx⟩

theorem live {x} (h : x ∈ A) : x ≠ 0 := fun e => H.avoid (e ▸ h)

theorem not_binary (ha : side χ a+side χ a = 0) (hb : side χ b+side χ b = 0) :
    False := by
  let : NeZero q := ⟨H.hq.ne'⟩
  have vanish (x) : side χ x+side χ x = 0 := by
    have h : side χ x = Center.det x b • side χ a+Center.det a x • side χ b := by
      simpa only [map_add,map_zsmul] using (congrArg (side χ) (H.frame.coords x)).symm
    rw [h,add_add_add_comm,← smul_add,← smul_add,ha,hb,smul_zero,smul_zero,add_zero]
  obtain ⟨hv,hm,hd,x,hx⟩ := H.values
  let v := side χ (1,1)
  let m := χ (level 2 (a+b))
  let t := χ (level 1 x)
  have ev : v+v = 0 := vanish _
  have nv : v ≠ 0 := H.live hv
  have nm : m ≠ 0 := H.live hm
  have ne : m ≠ v := fun e => H.live hd ((congrArg (·+v) e).trans ev)
  have sub : ({v,m,m+v} : Finset _) ⊆ A := by simp [insert_subset_iff,hv,hm,hd,v,m]
  have eq : A = {v,m,m+v} := (eq_of_subset_of_card_le sub (by
    simp [H.card,ne.symm,nv,show v ≠ m+v by simpa using nm])).symm
  have h : m+m = (t+t)+(t+t) := by
    unfold m t
    have dd (n : ℤ) (p : Point) : χ (level n p)+χ (level n p) =
        n • χ (level 1 0)+n • χ (level 1 0) := by
      rw [level_mark χ n p,add_add_add_comm,vanish,add_zero]
    rw [dd,dd,two_smul,one_smul]
  apply ne
  apply involution_unique nm nv _ ev
  change t ∈ A at hx
  rw [eq,mem_insert,mem_insert,mem_singleton] at hx
  have zero : m+m = (m+m)+(m+m) → m+m = 0 := fun eq =>
    add_left_cancel (show m+m+(m+m) = m+m+0 by rw [add_zero]; exact eq.symm)
  rcases hx with e|e|e
  · rw [h,e,ev,add_zero]
  · exact zero (by rwa [e] at h)
  exact zero (by rwa [e,add_add_add_comm m v m v,ev,add_zero] at h)

theorem progression : ∃ s, s ≠ 0 ∧ s+s ≠ 0 ∧ Progression A s := by
  by_contra hn
  have twice {p} (e : p = a ∨ p = b) : side χ p+side χ p = 0 := by
    by_cases h : side χ p = 0
    · simp [h]
    by_contra h2
    exact hn ⟨_,h,h2,(H.repeat_edge e h).progression h h2 H.card⟩
  exact H.not_binary (twice (.inl rfl)) (twice (.inr rfl))

end Normal
end UniformCount.Columns
