module

public import UniformCount.EdgeBox
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Each nonzero upper edge mark occurs as a difference twice, with
different starting values. This forces a progression unless the two
upper edge marks are both killed by two. -/

@[expose] public section
noncomputable section
namespace UniformCount.Columns
open Finset SiteFrame
open Planar (Point)
open Center (real)

variable {G : Type} [AddCommGroup G]

def horizontal : Point →+ XYZ where
  toFun := level 0
  map_zero' := by funext i; fin_cases i <;> rfl
  map_add' := by intros; funext i; fin_cases i <;> simp [level]

def side (χ : XYZ →+ G) : Point →+ G := χ.comp horizontal

theorem level_add (n : ℤ) (x y) : level n (x+y) = level n x+horizontal y := by
  funext i; fin_cases i <;> simp [level,horizontal]

theorem level_mark (χ : XYZ →+ G) (n : ℤ) (x) :
    χ (level n x) = n • χ (level 1 0)+side χ x := by
  have eq : level n x = n • level 1 0+horizontal x := by
    funext i; fin_cases i <;> simp [level,horizontal]
  rw [eq,map_add,map_zsmul]; rfl

def Repeated (A : Finset G) (s : G) :=
  ∃ x y, x ≠ y ∧ x ∈ A ∧ x+s ∈ A ∧ y ∈ A ∧ y+s ∈ A

def Progression [DecidableEq G] (A : Finset G) (s : G) := ∃ t, A = {t,t+s,t+s+s}

theorem Repeated.chain {A : Finset G} {s} (h : Repeated A s) (hs : s ≠ 0) (hc : A.card = 3) :
    ∃ t, t ∈ A ∧ t+s ∈ A ∧ t+s+s ∈ A := by
  classical
  obtain ⟨x,y,ne,hx,hx',hy,hy'⟩ := h
  by_cases h1 : x+s = y
  · subst y; exact ⟨x,hx,hx',hy'⟩
  by_cases h2 : y+s = x
  · subst x; exact ⟨y,hy,hy',hx'⟩
  have sub : ({x,x+s,y,y+s} : Finset G) ⊆ A := by simp [insert_subset_iff,hx,hx',hy,hy']
  have e := card_le_card sub
  simp [ne,h1,Ne.symm h2,hs,hc] at e

theorem Repeated.progression [DecidableEq G] {A : Finset G} {s} (h : Repeated A s)
    (hs : s ≠ 0) (h2 : s+s ≠ 0) (hc : A.card = 3) : Progression A s := by
  classical
  obtain ⟨t,ht,ht',ht''⟩ := h.chain hs hc
  have neq (x) : x ≠ x+s := by simpa using hs
  have ne : t ≠ t+s+s := by simpa [add_assoc] using h2
  exact ⟨t,(eq_of_subset_of_card_le (by simp [insert_subset_iff,ht,ht',ht''])
    (by simp [hc,ne,neq t,neq (t+s)])).symm⟩

variable {a b : Point} {u w : Seven} {q : ℕ} {χ : XYZ →+ ZMod q} {A : Finset (ZMod q)}

theorem Normal.repeat_edge (H : Normal a b u χ A) {p : Point}
    (e : p = a ∨ p = b) (hp : side χ p ≠ 0) : Repeated A (side χ p) := by
  let : NeZero q := ⟨H.hq.ne'⟩
  obtain ⟨w,S⟩ := H.slack
  obtain ⟨r,hr⟩ := S.strips a b p e
  have marks {x} (h : Center.Placed (edgeAxes p) (edgeWeights w) r x) :
      χ (level 2 x) ∈ A ∧ χ (level 2 x)+side χ p ∈ A := by
    obtain ⟨s,t,hs,ht,eq⟩ := edge_parts h
    refine ⟨H.mark (H.slice S hs (hr t ht.1 (by linarith [ht.2])) eq (level_ne (by decide) _)),?_⟩
    have eh := H.mark (H.slice S hs (hr (t+1) (by linarith [ht.1]) (by linarith [ht.2]))
      (p := x+p) (by rw [map_add,eq]; module) (level_ne (by decide) _))
    rw [level_add,map_add] at eh; exact eh
  obtain ⟨x,y,hx,hy,he⟩ := S.edge_place hp r
  exact ⟨_,_,by simpa only [level_mark χ 2,ne_eq,add_right_inj] using he,
    (marks hx).1,(marks hx).2,(marks hy).1,(marks hy).2⟩

end UniformCount.Columns
