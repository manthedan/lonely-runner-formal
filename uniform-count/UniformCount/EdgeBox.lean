module

public import UniformCount.RoofStrips
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! After setting aside a unit step, a strip retains a translated
planar box of weight above three. Its only possible heavy line is the
direction of the strip itself. -/

@[expose] public section
noncomputable section
namespace UniformCount.Columns
open Finset SiteFrame Center
open Planar (Point)

variable {a b : Point} {u w : Seven} {q : ℕ} {χ : XYZ →+ ZMod q} {A : Finset (ZMod q)}

def axes : Fin 3 → Point := ![(1,0),(0,1),(1,1)]
def bottomWeights (w : Seven) := ![w 0,w 1,w 2]

def edgeAxes (p : Point) : Fin 4 → Point := ![(1,0),(0,1),(1,1),p]
def edgeWeights (w : Seven) := ![w 0,w 1,w 2,spare w]

theorem Slack.base_bound (S : Slack u w) {p r} (f : Frame p r) :
    (if Center.det p (1,0) = 0 then w 0 else 0)+
    (if Center.det p (0,1) = 0 then w 1 else 0)+
    (if Center.det p (1,1) = 0 then w 2 else 0) ≤ 1 := by
  have ne := f.ne
  have h : p.1 ≠ 0 ∨ p.2 ≠ 0 := by by_contra! he; exact ne (Prod.ext he.1 he.2)
  simp [Center.det]
  split_ifs <;> first | omega | linarith [S.upper 0,S.upper 1,S.upper 2]

theorem Slack.base_cap (S : Slack u w) : Cap axes (bottomWeights w) 1 := by
  intro p r f
  rw [mass,line,sum_filter,Fin.sum_univ_three]; exact S.base_bound f

theorem Slack.base_place (S : Slack u w) (r : Vec) :
    ∃ p s, FloorHit w s ∧ real p = s+r := by
  obtain ⟨p,t,ht,he⟩ := placed_cover (v := axes) (w := bottomWeights w)
    (by intro i; fin_cases i; exact (S.lower 0).le; exact (S.lower 1).le; exact (S.lower 2).le)
    (by decide) (by rw [Fin.sum_univ_three]; exact S.low) S.base_cap r
  refine ⟨p,mix axes t,⟨t 0,t 1,t 2,ht 0,ht 1,ht 2,?_⟩,by rw [he,add_comm]⟩
  ext <;> simp [mix,Fin.sum_univ_three,axes]

theorem Normal.first (H : Normal a b u χ A) (S : Slack u w) :
    ∃ p, Site (columns a b) u (level 1 p) := by
  obtain ⟨p,s,hs,he⟩ := S.base_place ((1-w 3) • real a)
  have hh : RoofHit a b w 1 ((1-w 3) • real a) :=
    ⟨w 3,1-w 3,0,0,⟨(S.lower 3).le,le_rfl⟩,⟨by linarith [S.upper 3],
      by linarith [S.pair 3 4 (by decide)]⟩,⟨le_rfl,(S.lower 5).le⟩,
      ⟨le_rfl,(S.lower 6).le⟩,by simp,by simp⟩
  exact ⟨p,H.slice S hs hh he (level_ne (by decide) _)⟩

theorem Slack.edge_place (S : Slack u w) {G : Type} [AddCommGroup G] [Finite G]
    {p : Point} {ψ : Point →+ G} (hp : ψ p ≠ 0) (r : Vec) :
    ∃ x y, Placed (edgeAxes p) (edgeWeights w) r x ∧
      Placed (edgeAxes p) (edgeWeights w) r y ∧ ψ x ≠ ψ y := by
  have nz : p ≠ 0 := fun h => hp (by rw [h,map_zero])
  have eq (d) : mass (edgeAxes p) (edgeWeights w) d =
      mass axes (bottomWeights w) d + if Center.det d p = 0 then spare w else 0 := by
    unfold mass line; rw [sum_filter,sum_filter,Fin.sum_univ_four,Fin.sum_univ_three]; rfl
  apply varies _ _ _ _ hp _ r
  · intro i; fin_cases i
    · exact (S.lower 0).le
    · exact (S.lower 1).le
    · exact (S.lower 2).le
    exact S.rem.1.le
  · intro i; fin_cases i <;> simp [edgeAxes,nz]
  · rw [Fin.sum_univ_four]
    change 3 < w 0+w 1+w 2+spare w
    unfold spare; linarith [S.size]
  · intro d e f; rw [eq]; split <;> linarith [S.base_cap d e f,S.rem.2]
  intro d e f h
  rw [eq] at h
  split at h; assumption; linarith [S.base_cap d e f]

theorem edge_parts {p x : Point} {r : Vec} (h : Placed (edgeAxes p) (edgeWeights w) r x) :
    ∃ s t, FloorHit w s ∧ (0 ≤ t ∧ t ≤ spare w) ∧ real x = s+(r+t • real p) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨(f 0+f 2,f 1+f 2),f 3,⟨f 0,f 1,f 2,hf 0,hf 1,hf 2,rfl⟩,hf 3,?_⟩
  rw [he]
  ext <;> simp [mix,Fin.sum_univ_four,edgeAxes] <;> ring

end UniformCount.Columns
