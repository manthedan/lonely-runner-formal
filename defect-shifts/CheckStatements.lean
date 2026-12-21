module
import Challenge
import Mathlib.Analysis.Normed.Group.AddCircle

namespace Audit
open DefectShifts

example (x : ℝ) : distZ x = |x - (round x : ℝ)| := rfl
example (x : ℝ) : distZ x = ‖(x : UnitAddCircle)‖ := UnitAddCircle.norm_eq.symm

example (V : Finset ℕ) (a : ℕ → ℝ) (r : ℝ) :
    Exact V a r ↔ (∀ t : ℝ, ∃ v ∈ V, distZ (v*t-a v) ≤ r) ∧
      ∃ t : ℝ, (∀ v ∈ V, r ≤ distZ (v*t-a v)) ∧ ∃ v ∈ V, distZ (v*t-a v) = r := by
  constructor
  · rintro ⟨h,t,g⟩
    obtain ⟨v,hv,e⟩ := h t
    exact ⟨h,t,g,v,hv,le_antisymm e (g v hv)⟩
  · rintro ⟨h,t,g,_⟩
    exact ⟨h,t,g⟩

example (a : ℕ → ℝ) : Exact {1} a (1/2) := by
  constructor
  · intro t
    exact ⟨1,by simp,abs_sub_round _⟩
  · refine ⟨a 1 + 1/2, fun v hv => ?_⟩
    obtain rfl := Finset.mem_singleton.mp hv
    simp [distZ, round_two_inv]
    norm_num

example (a : ℝ) :
    ∃ t, Good {1} (fun v => if v = 1 then a else 0) (min (halfLevel {1}) (1/4)) t :=
  fold_half_level _ _ (by simp) (by simp) a

example : ∀ v ∈ Finset.Icc 1 6, 0 < (v:ℤ)%7 := by decide
example : Set.InjOn (fun v : ℕ => (v:ℤ)%7) ↑(Finset.Icc 1 6) := by
  intro u hu v hv h
  simp at hu hv
  change (u:ℤ)%7 = (v:ℤ)%7 at h
  omega

example (a b : ℝ) : ∃ t, Good (Finset.Icc 1 6) (pair 1 2 a b) (1/(7:ℝ)) t := by
  apply residue_survival_two_defect_even _ 7 (by decide) (by decide) (by decide)
    (by decide) _ _ _ (by decide) (by decide) (by decide)
  intro u hu v hv h
  simp at hu hv
  change (u:ℤ)%7 = (v:ℤ)%7 at h
  omega

-- The global minimum includes the corner supported on speeds 2 and 3.
example : min (halfLevel {1,2,3,5}) (1/4) < 17/72 := by
  apply lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt _ other_half_smaller.2)
  unfold halfLevel
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro r ⟨B,_,g⟩
    obtain ⟨v,_,h⟩ := g.1 0
    exact (abs_nonneg _).trans h
  · exact ⟨{2,3},by decide,other_half_smaller.1⟩
