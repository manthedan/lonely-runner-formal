module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Five shifted runners that are never lonely

The witness of Section 1.1, due to Blanco, Criado and Santos: for the speeds `(1, 2, 3, 4, 5)` and
the shifts `(0, 46, 38, 47, 72) / 94` the largest value over all real times of
`minᵢ ‖vᵢ t + φᵢ‖` is exactly `15/94 < 1/6`. The norm on `UnitAddCircle` is the distance to the
nearest integer. -/

@[expose] public section
noncomputable section

namespace Paper1

/-- The speeds `(1, 2, 3, 4, 5)`. -/
def fiveSpeeds : Fin 5 → ℝ := ![1, 2, 3, 4, 5]

/-- The shifts `(0, 46, 38, 47, 72) / 94`. -/
def fiveShifts : Fin 5 → ℝ := ![0 / 94, 46 / 94, 38 / 94, 47 / 94, 72 / 94]

theorem norm_coe_le {x c : ℝ} (k : ℤ) (h₁ : k - c ≤ x) (h₂ : x ≤ k + c) :
    ‖(x : UnitAddCircle)‖ ≤ c := by
  rw [UnitAddCircle.norm_eq]
  exact (round_le x k).trans (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem le_norm_coe {x c : ℝ} (k : ℤ) (h₁ : k + c ≤ x) (h₂ : x ≤ k + 1 - c) :
    c ≤ ‖(x : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]
  rcases le_or_gt (round x) k with h | h
  · have h : (round x : ℝ) ≤ k := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have h : (k : ℝ) + 1 ≤ round x := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)

/-- At every real time some runner is within `15/94` of the origin, and `15/94 < 1/6`. The proof
covers `[0, 1]` by eleven intervals, on each of which one runner stays close to one integer. -/
theorem shifted_five_counterexample :
    (∀ t : ℝ, ∃ i : Fin 5, ‖((fiveSpeeds i * t + fiveShifts i : ℝ) : UnitAddCircle)‖ ≤ 15 / 94) ∧
      (15 / 94 : ℝ) < 1 / 6 := by
  refine ⟨fun t => ?_, by norm_num⟩
  have h₀ := Int.floor_le t
  have h₁ := Int.lt_floor_add_one t
  generalize ⌊t⌋ = z at h₀ h₁
  have close (i : Fin 5) (k : ℤ) (h₁ : k - 15 / 94 ≤ fiveSpeeds i * t + fiveShifts i)
      (h₂ : fiveSpeeds i * t + fiveShifts i ≤ k + 15 / 94) :
      ∃ i : Fin 5, ‖((fiveSpeeds i * t + fiveShifts i : ℝ) : UnitAddCircle)‖ ≤ 15 / 94 :=
    ⟨i, norm_coe_le k h₁ h₂⟩
  simp only [fiveSpeeds, fiveShifts] at close ⊢
  rcases le_total t (z + 15 / 94) with c₁ | c₁
  · exact close 0 z (by simp; linarith) (by simp; linarith)
  rcases le_total t (z + 71 / 282) with c₂ | c₂
  · exact close 2 (3 * z + 1) (by simp; linarith) (by simp; linarith)
  rcases le_total t (z + 63 / 188) with c₃ | c₃
  · exact close 1 (2 * z + 1) (by simp; linarith) (by simp; linarith)
  rcases le_total t (z + 39 / 94) with c₄ | c₄
  · exact close 3 (4 * z + 2) (by simp; linarith) (by simp; linarith)
  rcases le_total t (z + 45 / 94) with c₅ | c₅
  · exact close 4 (5 * z + 3) (by simp; linarith) (by simp; linarith)
  rcases le_total t (z + 55 / 94) with c₆ | c₆
  · exact close 2 (3 * z + 2) (by simp; linarith) (by simp; linarith)
  rcases le_total t (z + 125 / 188) with c₇ | c₇
  · exact close 3 (4 * z + 3) (by simp; linarith) (by simp; linarith)
  rcases le_total t (z + 319 / 470) with c₈ | c₈
  · exact close 4 (5 * z + 4) (by simp; linarith) (by simp; linarith)
  rcases le_total t (z + 157 / 188) with c₉ | c₉
  · exact close 1 (2 * z + 2) (by simp; linarith) (by simp; linarith)
  rcases le_total t (z + 259 / 282) with c₁₀ | c₁₀
  · exact close 2 (3 * z + 3) (by simp; linarith) (by simp; linarith)
  · exact close 0 (z + 1) (by simp; linarith) (by simp; linarith)

/-- The bound is attained at `t = 45/94`: every runner is then at distance at least `15/94`. -/
theorem shifted_five_attained (i : Fin 5) :
    15 / 94 ≤ ‖((fiveSpeeds i * (45 / 94) + fiveShifts i : ℝ) : UnitAddCircle)‖ := by
  fin_cases i <;> simp only [fiveSpeeds, fiveShifts]
  · exact le_norm_coe 0 (by norm_num) (by norm_num)
  · exact le_norm_coe 1 (by norm_num) (by norm_num)
  · exact le_norm_coe 1 (by norm_num) (by norm_num)
  · exact le_norm_coe 2 (by norm_num) (by norm_num)
  · exact le_norm_coe 3 (by norm_num) (by norm_num)

/-- Section 1.1: `max_t minᵢ ‖vᵢ t + φᵢ‖ = 15/94`. -/
theorem shifted_five_max :
    IsGreatest (Set.range fun t : ℝ =>
      ⨅ i : Fin 5, ‖((fiveSpeeds i * t + fiveShifts i : ℝ) : UnitAddCircle)‖) (15 / 94) := by
  have hle (t : ℝ) : ⨅ i : Fin 5, ‖((fiveSpeeds i * t + fiveShifts i : ℝ) : UnitAddCircle)‖ ≤
      15 / 94 := by
    obtain ⟨i, hi⟩ := shifted_five_counterexample.1 t
    exact (ciInf_le (Set.finite_range _).bddBelow i).trans hi
  refine ⟨⟨45 / 94, le_antisymm (hle _) (le_ciInf shifted_five_attained)⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hle t

/-- The shifted lonely runner conjecture fails for these five runners: no time puts all of them at
distance at least `1/6` from the origin. -/
theorem shifted_five_not_lonely :
    ¬ ∃ t : ℝ, ∀ i : Fin 5, 1 / 6 ≤ ‖((fiveSpeeds i * t + fiveShifts i : ℝ) : UnitAddCircle)‖ := by
  rintro ⟨t, ht⟩
  obtain ⟨i, hi⟩ := shifted_five_counterexample.1 t
  linarith [ht i, shifted_five_counterexample.2]

end Paper1
