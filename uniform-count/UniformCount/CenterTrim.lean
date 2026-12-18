module

public import UniformCount.CenterShift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Trimming one unit of weight on a line. A large determinant forces
extra breadth even after trimming a second line. -/

@[expose] public section
noncomputable section
namespace UniformCount.Center
open Finset
open Planar (Point)

variable {I G : Type} [Fintype I] [AddCommGroup G]
  {v : I → Point} {w u : I → ℝ} {p q r s : Point} {a : Vec}
  {χ : Point →+ G} {A : Finset G}

def Active (v : I → Point) (w : I → ℝ) (χ : Point →+ G) :=
  ∀ p q, Frame p q → 1 < mass v w p → χ p ≠ 0

theorem Active.sub (ha : Active v w χ) (hu : ∀ i, 0 ≤ u i) : Active v (w-u) χ :=
  fun p q h hm => ha p q h (hm.trans_le (sum_le_sum fun i _ => sub_le_self (w i) (hu i)))

def trim (v : I → Point) (w : I → ℝ) (p : Point) : I → ℝ :=
  fun i => part v w p i / mass v w p

theorem trim_line (v : I → Point) (w : I → ℝ) (p : Point) :
    part v (trim v w p) p = trim v w p := by
  ext i
  by_cases h : det p (v i) = 0 <;> simp [part,trim,h]

theorem trim_sum (hp : 1 < mass v w p) : ∑ i, trim v w p i = 1 := by
  unfold trim
  rw [← sum_div,part_sum,div_self (by linarith : mass v w p ≠ 0)]

theorem trim_mass (hp : 1 < mass v w p) :
    mass v (w-trim v w p) p = mass v w p-1 := by
  have e : mass v (trim v w p) p = 1 := by rw [← part_sum,trim_line,trim_sum hp]
  simp only [mass,Pi.sub_apply,sum_sub_distrib] at e ⊢
  rw [e]

theorem Frame.trim_step (h : Frame p q) (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hp : 1 < mass v w p) : Step v w (trim v w p) p := by
  have hm : 0 < mass v w p := by linarith
  have ht i : 0 ≤ trim v w p i ∧ trim v w p i ≤ w i := by
    unfold trim part; split
    · exact ⟨div_nonneg (hw i) hm.le, div_le_self (hw i) hp.le⟩
    simp [hw i]
  refine ⟨ht,(trim_sum hp).le,?_⟩
  have e : mass v (trim v w p) p = 1 := by rw [← part_sum,trim_line,trim_sum hp]
  simpa only [trim_line] using h.segment (fun i => (ht i).1) hn (s := 1/2) (by rw [e]; norm_num)

omit [Fintype I] in
theorem Frame.off_line (h : Frame p q) (hn : ∀ i, v i ≠ 0) (hr : det r p ≠ 0)
    (i : I) (hi : det p (v i) = 0) : det r (v i) ≠ 0 := by
  have ne : det (v i) q ≠ 0 := fun e => hn i (by rw [h.parallel hi,e,zero_smul])
  rw [h.parallel hi,det_mul]
  exact mul_ne_zero ne hr

theorem Frame.trim_other (h : Frame p q) (hn : ∀ i, v i ≠ 0) (hr : det r p ≠ 0) :
    mass v (w-trim v w r) p = mass v w p := by
  apply sum_congr rfl
  intro i hi
  simp [trim,part,h.off_line hn hr i (mem_filter.mp hi).2]

theorem Frame.trim_cap (h : Frame p q) (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hc : Cap v w 2) (hp : 1 < mass v w p)
    (hl : ∀ r s, Frame r s → 1 < mass v w r → det p r = 0) :
    Cap v (w-trim v w p) 1 := by
  intro r s f
  by_cases he : 1 < mass v w r
  · unfold mass
    rw [h.same (hl _ _ f he) f.ne]
    change mass _ _ _ ≤ _
    rw [trim_mass hp]; linarith [hc p q h]
  exact (sum_le_sum fun i _ => sub_le_self (w i) ((h.trim_step hw hn hp).1 i).1).trans
    (le_of_not_gt he)

theorem det_rev {p r : Point} (h : det p r ≠ 0) : det r p ≠ 0 := by
  rw [det_swap]; exact neg_ne_zero.mpr h

theorem Frame.extra (h : Frame p q) (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (he : 1 < |det r p|) :
    (∑ i, w i) + mass v w p ≤ mass v w r + breadth v w r := by
  simp only [mass,line,sum_filter,breadth,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hp : det p (v i) = 0
  · have hd : (2:ℝ) ≤ |(det r (v i):ℝ)| := by
      have ne : det (v i) q ≠ 0 := fun e => hn i (by rw [h.parallel hp,e,zero_smul])
      have ha : 1 ≤ |det (v i) q| := Int.add_one_le_iff.mpr (abs_pos.mpr ne)
      rw [h.parallel hp,det_mul]
      exact_mod_cast (show 2 ≤ |det (v i) q*det r p| by
        rw [abs_mul]; nlinarith [show 2 ≤ |det r p| by omega])
    rw [ite_eq_left hp,ite_eq_right (h.off_line hn (by intro e; simp [e] at he) i hp)]
    nlinarith [hw i]
  rw [ite_eq_right hp]
  split
  next e => simp [e]
  next e =>
    have ha : (1:ℝ) ≤ |(det r (v i):ℝ)| := by
      exact_mod_cast (show 1 ≤ |det r (v i)| from Int.add_one_le_iff.mpr (abs_pos.mpr e))
    nlinarith [hw i]

end UniformCount.Center
