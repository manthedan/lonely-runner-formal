module

public import UniformCount.CenterMarks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! Passing from closed centered counts to open positive counts.
Directions projected to zero can be retained with weight zero. -/

@[expose] public section
noncomputable section
namespace UniformCount.Center
open Finset
open Planar (Point)

variable {I G : Type} [Fintype I] [AddCommGroup G] [Finite G]
  {v : I → Point} {w : I → ℝ} {χ : Point →+ G} {A : Finset G}

def Open (w t : I → ℝ) :=
  ∀ i, (w i = 0 ∧ t i = 0) ∨ (0 < t i ∧ t i < w i)

theorem closed_zero (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i = 0 → w i = 0)
    (hc : Cap v w 2) (hm : (A.card:ℝ)+2 < ∑ i, w i)
    {a} (ha : Holds v w a χ A) (h0 : 0 ∉ A) (hl : A.card = 2 ∨ A.card = 3)
    (hr : Rigid A) (hk : ∀ p q, Frame p q → χ p = 0 → 1 < mass v w p →
      (A.card:ℝ)+1 < breadth v w p) : False := by
  let u i := if v i = 0 then ((1,0) : Point) else v i
  have eq (p) : mass u w p = mass v w p := by
    simp only [mass,line,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : v i = 0
    · simp [hn i h]
    simp [u,h]
  have he (p) : breadth u w p = breadth v w p := by
    apply sum_congr rfl
    intro i _
    by_cases h : v i = 0
    · simp [hn i h]
    simp [u,h]
  have hu i : u i ≠ 0 := by unfold u; split; decide; assumption
  have ha' : Holds u w a χ A := by
    rintro x ⟨t,ht,he⟩
    apply ha
    refine ⟨t,ht,Eq.trans ?_ he⟩
    apply sum_congr rfl
    intro i _
    by_cases h : v i = 0
    · have hz : t i = 0 := abs_eq_zero.mp (le_antisymm (by linarith [ht i,hn i h]) (abs_nonneg _))
      simp [hz]
    simp [u,h]
  have ac : Active u w χ := by
    intro p q h hp hz
    exact (hk p q h hz (hp.trans_eq (eq p))).not_ge
      ((he p).symm.le.trans (h.count hw hu hp.le hz ha' h0))
  have hc' : Cap u w 2 := fun p q h => (eq p).le.trans (hc p q h)
  rcases hl with hl|hl <;> norm_num [hl] at hm
  · exact two hw hu hc' hm ac ha' h0 hl.le
  exact three hw hu hc' hm ac ha' h0 hl.le hr

theorem escape (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i = 0 → w i = 0)
    (hc : Cap v w 2) {L : ℝ} (hm : (A.card:ℝ)+2 < L) (hm' : L ≤ ∑ i, w i)
    (h0 : 0 ∉ A) (hl : A.card = 2 ∨ A.card = 3) (hr : Rigid A)
    (hk : ∀ p q, Frame p q → χ p = 0 → 1 < mass v w p → L-1 ≤ breadth v w p)
    (ha : ∀ t, Open w t → ∀ p, mix v t = real p → χ p ∈ A) : False := by
  have hp : 0 < L := by linarith [Nat.cast_nonneg (α := ℝ) A.card]
  obtain ⟨s,hs,hs'⟩ := exists_between ((div_lt_one hp).mpr hm)
  have hs0 : 0 < s := lt_trans (div_pos (by positivity) hp) hs
  have hh := (div_lt_iff₀ hp).mp hs
  let u i := s*w i
  have hu i : 0 ≤ u i := mul_nonneg hs0.le (hw i)
  have le i : u i ≤ w i := mul_le_of_le_one_left (hw i) hs'.le
  have hm'' : (A.card:ℝ)+2 < ∑ i, u i := by
    unfold u; rw [← mul_sum]; exact hh.trans_le (mul_le_mul_of_nonneg_left hm' hs0.le)
  let a i := w i/2
  refine closed_zero (v := v) (a := mix v a) (χ := χ) hu
    (fun i hi => by simp [u,hn i hi])
    (fun p q h => (sum_le_sum fun i _ => le i).trans (hc p q h)) hm'' ?_ h0 hl hr ?_
  · rintro p ⟨t,ht,he⟩
    apply ha (t+a)
    · intro i
      have h : 2*|t i| ≤ s*w i := ht i
      rw [Pi.add_apply]
      unfold a
      rcases (hw i).eq_or_lt with hi|hi
      · left; refine ⟨hi.symm,?_⟩
        rw [← hi,mul_zero] at h
        linarith [le_abs_self (t i),neg_le_abs (t i)]
      right
      have lt := mul_lt_of_lt_one_left hi hs'
      constructor <;> linarith [le_abs_self (t i),neg_le_abs (t i)]
    rw [sub_eq_iff_eq_add.mp he.symm]
    simp [mix,add_smul,sum_add_distrib]
  intro p q h hz h1
  have hb := hk p q h hz (h1.trans_le (sum_le_sum fun i _ => le i))
  have eq : breadth v u p = s*breadth v w p := by simp [breadth,u,mul_assoc,mul_sum]
  linarith [mul_le_mul_of_nonneg_left hb hs0.le]

end UniformCount.Center
