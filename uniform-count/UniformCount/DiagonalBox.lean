module

public import UniformCount.DiagonalGrid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The planar list for the odd coset. Halve the two lower axis
weights and keep the lower diagonal. The two upper diagonals retain
one interval each. The only possible heavy line is the lower diagonal. -/

@[expose] public section
noncomputable section
namespace UniformCount.Columns
open Finset Center
open Planar (Point)

def slants (r s : Point) : Fin 5 → Point :=
  ![(1,1),(1,-1),(1,0),r,s]

def widths (w : Seven) : Fin 5 → ℝ :=
  ![w 0/2,w 1/2,w 2,w 3+w 6-1,w 4+w 5-1]

theorem sum_five {G : Type} [AddCommMonoid G] (f : Fin 5 → G) :
    ∑ i, f i = f 0+f 1+f 2+f 3+f 4 := by simp [Fin.sum_univ_succ,add_assoc]

variable {a b r s : Point} {u w : Seven} {ψ : XYZ →+ ZMod 6}

theorem Slack.width_bounds (S : Slack u w) (i) : 0 ≤ widths w i ∧ widths w i ≤ 1 := by
  fin_cases i <;> simp [widths] <;> constructor <;>
    linarith [S.lower 0,S.lower 1,S.lower 2,S.upper 0,S.upper 1,S.upper 2,
      S.upper 3,S.upper 4,S.upper 5,S.upper 6,S.pair 3 6 (by decide),S.pair 4 5 (by decide)]

theorem Slack.width_total (S : Slack u w) : 3 < ∑ i, widths w i := by
  simp [sum_five,widths]
  linarith [S.size,S.upper 0,S.upper 1]

namespace Tilted
variable (T : Tilted a b r s)
include T

theorem nonzero (i) : slants r s i ≠ 0 := by
  have h1 := T.frame.ne
  have h2 := T.frame.flip.ne
  fin_cases i <;> simp [slants,h1,h2]

theorem line_bound (S : Slack u w) {p q} (h : Frame p q) :
    mass (slants r s) (widths w) p ≤ 1+(if Center.det p (1,0) = 0 then w 2 else 0) := by
  let v := slants r s
  let K := (Center.line v p).erase 2
  have small : K.card ≤ 1 := by
    by_contra! hc
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp hc
    obtain ⟨i2,ei⟩ := mem_erase.mp hi
    obtain ⟨j2,ej⟩ := mem_erase.mp hj
    have e : Center.det (v i) (v j) = 0 := by
      rw [h.parallel (mem_filter.mp ei).2,h.parallel (mem_filter.mp ej).2,
        Center.det_mul,Center.det_swap _ p,Center.det_mul,Center.det_self,mul_zero,neg_zero,mul_zero]
    have bad (i j : Fin 5) (hij : i < j) (hi : i ≠ 2) (hj : j ≠ 2) : Center.det (v i) (v j) ≠ 0 := by
      have rs : Center.det r s ≠ 0 := by rw [T.frame]; decide
      fin_cases i <;> fin_cases j <;>
        first | exact (hi rfl).elim | exact (hj rfl).elim | exact absurd hij (by decide) |
          exact T.first.1 | exact T.first.2 | exact T.second.1 | exact T.second.2 |
          exact rs | exact (show Center.det (1,1) (1,-1) ≠ 0 by decide)
    rcases lt_or_gt_of_ne ne with l|l
    · exact bad _ _ l i2 j2 e
    exact det_rev (bad _ _ l j2 i2) e
  have low : (∑ i ∈ K, widths w i) ≤ 1 := by
    have h' := sum_le_sum (s := K) fun i _ => (S.width_bounds i).2
    simpa using h'.trans (by simpa using (show (K.card:ℝ) ≤ 1 by exact_mod_cast small))
  by_cases h2 : 2 ∈ Center.line v p
  · have he : Center.det p (1,0) = 0 := (mem_filter.mp h2).2
    unfold mass
    rw [← sum_erase_add _ _ h2,ite_eq_left he]
    exact add_le_add_left low _
  have he : Center.det p (1,0) ≠ 0 := fun e => h2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [ite_eq_right he,add_zero]
  unfold K at low
  rw [erase_eq_of_notMem h2] at low
  exact low

theorem variation (S : Slack u w) (H : Normal a b u ψ band) (d : Vec) :
    ∃ x y, Placed (slants r s) (widths w) d x ∧ Placed (slants r s) (widths w) d y ∧
      side ψ (tilt x) ≠ side ψ (tilt y) := by
  apply varies (χ := (side ψ).comp tilt) (p := (1,0)) (fun i => (S.width_bounds i).1)
    T.nonzero S.width_total _ _ _ d
  · intro p q f
    apply (T.line_bound S f).trans
    split <;> linarith [S.upper 2]
  · exact H.live (show side ψ (tilt (1,0)) ∈ band by simpa [tilt] using H.values.1)
  intro p q f hm
  have h := T.line_bound S f
  split at h; assumption; linarith

end Tilted
end UniformCount.Columns
