module

public import UniformCount.GlobalSupport
public import UniformCount.CenterVariation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Shrink the seven capacities to retain mass above six. The smaller
closed intervals can be used even at their endpoints. -/

@[expose] public section
noncomputable section
namespace UniformCount.Columns
open Finset SiteFrame
open Planar (Point)
open Center (Vec real)

abbrev Seven := Fin 7 → ℝ

structure Slack (u w : Seven) : Prop where
  lower : ∀ i, 0 < w i
  strict : ∀ i, w i < u i
  upper : ∀ i, w i < 1
  total : 6 < ∑ i, w i

variable {a b : Point} {u w : Seven} {q : ℕ} {χ : XYZ →+ ZMod q} {A : Finset (ZMod q)}

theorem Normal.slack (H : Normal a b u χ A) : ∃ w, Slack u w := by
  have hp : 0 < ∑ i, u i := by linarith [H.mass]
  obtain ⟨s,hs,hs'⟩ := exists_between ((div_lt_one hp).mpr H.mass)
  have pos : 0 < s := lt_trans (div_pos (by norm_num) hp) hs
  have lt i := mul_lt_of_lt_one_left (H.hw i).1 hs'
  exact ⟨fun i => s*u i,fun i => mul_pos pos (H.hw i).1,lt,fun i => (lt i).trans (H.hw i).2,
    by rw [← mul_sum]; exact (div_lt_iff₀ hp).mp hs⟩

namespace Slack
variable (S : Slack u w)
include S

theorem size : 6 < w 0+w 1+w 2+w 3+w 4+w 5+w 6 := by
  simpa [Fin.sum_univ_succ,add_assoc] using S.total

theorem pair (i j : Fin 7) (hne : i ≠ j) : 1 < w i+w j := by
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset _))
    (f := fun l => 1-w l) (fun l _ _ => sub_nonneg.mpr (S.upper l).le)
  rw [sum_pair hne,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  norm_num at le
  linarith [S.total]

theorem low : 2 < w 0+w 1+w 2 := by linarith [S.size,S.upper 3,S.upper 4,S.upper 5,S.upper 6]
theorem high : 3 < w 3+w 4+w 5+w 6 := by linarith [S.size,S.upper 0,S.upper 1,S.upper 2]

end Slack

def FloorHit (w : Seven) (r : Vec) :=
  ∃ x y z : ℝ, (0 ≤ x ∧ x ≤ w 0) ∧ (0 ≤ y ∧ y ≤ w 1) ∧ (0 ≤ z ∧ z ≤ w 2) ∧
    r = (x+z,y+z)

def RoofHit (a b : Point) (w : Seven) (n : ℤ) (r : Vec) :=
  ∃ i j k l : ℝ, (0 ≤ i ∧ i ≤ w 3) ∧ (0 ≤ j ∧ j ≤ w 4) ∧
    (0 ≤ k ∧ k ≤ w 5) ∧ (0 ≤ l ∧ l ≤ w 6) ∧ i+j+k+l = n ∧
    r = (j+l) • real a+(k+l) • real b

theorem Normal.slice (H : Normal a b u χ A) (S : Slack u w)
    {r s : Vec} {n : ℤ} {p : Point} (fr : FloorHit w r) (rs : RoofHit a b w n s)
    (hp : real p = r+s) (hn : level n p ≠ 0) :
    Site (columns a b) u (level n p) := by
  obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := fr
  obtain ⟨i,j,k,l,hi,hj,hk,hl,h,rfl⟩ := rs
  let t : Seven := ![x,y,z,i,j,k,l]
  have fit m : 0 ≤ t m ∧ t m ≤ w m := by
    fin_cases m; exact hx; exact hy; exact hz; exact hi; exact hj; exact hk; exact hl
  have eq m : ∑ d, t d*columns a b d m = (level n p m:ℝ) := by
    have p1 := congrArg Prod.fst hp
    have p2 := congrArg Prod.snd hp
    simp at p1 p2
    fin_cases m <;> simp [Fin.sum_univ_succ,t,columns,level] <;> linarith
  apply H.site (fun m => ⟨(fit m).1,(fit m).2.trans_lt (S.strict m)⟩) _ eq
  by_contra! hh
  have zero := (sum_eq_zero_iff_of_nonneg (s := univ) (f := t) (fun m _ => (fit m).1)).mp
    (hh.antisymm (sum_nonneg fun m _ => (fit m).1))
  exact hn (funext fun m => by simpa [fun i => zero i (mem_univ i)] using (eq m).symm)

theorem level_ne {n : ℤ} (h : n ≠ 0) (p : Point) : level n p ≠ 0 :=
  fun e => h (congrFun e 0)

theorem Slack.floor_zero (S : Slack u w) : FloorHit w 0 :=
  ⟨0,0,0,⟨le_rfl,(S.lower 0).le⟩,⟨le_rfl,(S.lower 1).le⟩,⟨le_rfl,(S.lower 2).le⟩,by ext <;> simp⟩

theorem Slack.floor_diag (S : Slack u w) : FloorHit w (real (1,1)) :=
  ⟨1-w 2,1-w 2,w 2,⟨by linarith [S.upper 2],by linarith [S.pair 0 2 (by decide)]⟩,
    ⟨by linarith [S.upper 2],by linarith [S.pair 1 2 (by decide)]⟩,
    ⟨(S.lower 2).le,le_rfl⟩,by ext <;> simp⟩

theorem Normal.bottom (H : Normal a b u χ A) (S : Slack u w) :
    Site (columns a b) u (level 0 (1,1)) := by
  have ht : RoofHit a b w 0 0 := ⟨0,0,0,0,⟨le_rfl,(S.lower 3).le⟩,
    ⟨le_rfl,(S.lower 4).le⟩,⟨le_rfl,(S.lower 5).le⟩,⟨le_rfl,(S.lower 6).le⟩,by simp,by simp⟩
  exact H.slice S S.floor_diag ht (add_zero _).symm (by decide)

end UniformCount.Columns
