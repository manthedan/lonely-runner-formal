module
import Challenge
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Audit of the definitions and statements. This file imports only the
challenge and Mathlib. -/

namespace Audit
open RiffordFirstArrival

/-! ### Good times and `τ` -/

-- The norm is the distance to the nearest integer.
example (x : ℝ) : ‖(x : UnitAddCircle)‖ = |x - round x| := UnitAddCircle.norm_eq

-- Good times for two speeds, written out.
example (v : Fin 2 → ℝ) (t : ℝ) :
    IsGood v t ↔ 0 < t ∧ 1 / 3 ≤ |v 0 * t - round (v 0 * t)| ∧
      1 / 3 ≤ |v 1 * t - round (v 1 * t)| := by
  norm_num [IsGood, Fin.forall_fin_two, UnitAddCircle.norm_eq]

-- Equation (1.1) in the printed form, if there is a good time.
example {k : ℕ} [NeZero k] (v : Fin k → ℝ) (hv : 0 < v 0) (h : ∃ t, IsGood v t) :
    tau v = ((v 0 * sInf {t : ℝ | IsGood v t} : ℝ) : EReal) := by
  obtain ⟨t, ht, e⟩ := (tau_eq_min v hv).1 h
  rw [e, ht.csInf_eq]

-- `τ(v) < x` says that some good time comes before `x` laps of the slowest runner.
example {k : ℕ} [NeZero k] (v : Fin k → ℝ) (x : ℝ) :
    tau v < (x : EReal) ↔ ∃ t, IsGood v t ∧ v 0 * t < x := by
  simp only [tau, iInf_lt_iff, EReal.coe_lt_coe_iff, exists_prop]

-- Positive speeds in increasing order, also for integers.
example (v : Fin 3 → ℝ) : IsSpeeds v ↔ 0 < v 0 ∧ v 0 < v 1 ∧ v 1 < v 2 := by
  simp [IsSpeeds, Fin.strictMono_iff_lt_succ, Fin.forall_fin_two]
example {k : ℕ} [NeZero k] (v : Fin k → ℕ) :
    IsSpeeds (fun i => (v i : ℝ)) ↔ 0 < v 0 ∧ StrictMono v := by
  simp [IsSpeeds, StrictMono]

-- `S_k` and its integer version are least upper bounds of the values of `τ`.
example (k : ℕ) [NeZero k] : IsLUB {x | ∃ v : Fin k → ℝ, IsSpeeds v ∧ tau v = x} (S k) := by
  have : S k = sSup {x | ∃ v : Fin k → ℝ, IsSpeeds v ∧ tau v = x} := by
    exact (sSup_image (s := {v : Fin k → ℝ | IsSpeeds v}) (f := tau)).symm
  exact this ▸ isLUB_sSup _
example (k : ℕ) [NeZero k] : SInt k ≤ S k :=
  iSup₂_le fun v hv => le_iSup₂_of_le (fun i => (v i : ℝ)) hv le_rfl

-- `S₃ > S₄ < S₅`, as in Section 1.2.
example : S 4 < S 3 ∧ S 4 < S 5 := by
  rw [S_three.1, S_four.1, S_five.1]
  constructor <;> exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-! ### The profile (1.3) and trains -/

-- The printed cases overlap at three points. Both formulas agree there.
example : 475 / (11 * (725 / 133)) = (2527 / 319 : ℝ) ∧
    89167 / (2057 * (7163 / 1309)) = (2527 / 319 : ℝ) ∧
    89167 / (2057 * (89167 / 14399)) = (7 : ℝ) := by norm_num

-- `Φ` satisfies each printed line on its printed range.
example (ρ : ℝ) :
    (5 < ρ → ρ ≤ 725 / 133 → Phi ρ = 475 / (11 * ρ)) ∧
    (725 / 133 ≤ ρ → ρ ≤ 7163 / 1309 → Phi ρ = 2527 / 319) ∧
    (7163 / 1309 ≤ ρ → ρ ≤ 89167 / 14399 → Phi ρ = 89167 / (2057 * ρ)) ∧
    (85 / 13 < ρ → ρ < 361 / 55 → Phi ρ = 49 / ρ) ∧
    (89167 / 14399 < ρ → ρ ≤ 85 / 13 ∨ 361 / 55 ≤ ρ → Phi ρ = 7) := by
  refine ⟨fun _ h => ite_eq_left h, fun h h' => ?_, fun h h' => ?_, fun h h' => ?_, fun h h' => ?_⟩
  · rcases h.eq_or_lt with rfl | h
    · norm_num [Phi]
    · rw [Phi, ite_eq_right h.not_ge, ite_eq_left h']
  · have h1 : ¬ ρ ≤ 725 / 133 := by norm_num at *; linarith
    rcases h.eq_or_lt with rfl | h
    · norm_num [Phi]
    · rw [Phi, ite_eq_right h1, ite_eq_right h.not_ge, ite_eq_left h']
  · rw [Phi, ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_left ⟨h, h'⟩] <;> norm_num at * <;> linarith
  · rw [Phi, ite_eq_right, ite_eq_right, ite_eq_right h.not_ge, ite_eq_right]
    · rintro ⟨h1, h2⟩
      rcases h' with h' | h' <;> linarith
    all_goals norm_num at *; linarith

-- The train of `v` is the set of `s` at which the runner is within `1/D` of
-- its start at time `t = s/D`, as in (2.1).
example (D : ℕ) (hD : 0 < D) (v s : ℝ) (hv : 0 < v) :
    s ∈ train D v ↔ ‖((v * (s / D) : ℝ) : UnitAddCircle)‖ < 1 / D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have key (j : ℤ) : ((D * j - 1) / v < s ∧ s < (D * j + 1) / v) ↔
      |v * (s / D) - j| < 1 / D := by
    have e : v * (s / D) - j = (v * s - D * j) / D := by field_simp
    rw [e, abs_div, abs_of_pos hD', div_lt_div_iff_of_pos_right hD', abs_lt, div_lt_iff₀ hv,
      lt_div_iff₀ hv, mul_comm s v]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [train, Set.mem_ofPred_eq, key, UnitAddCircle.norm_eq]
  exact ⟨fun ⟨j, h⟩ => (round_le _ j).trans_lt h, fun h => ⟨_, h⟩⟩

/-! ### Progressions, Bonfioli's family and slow blocks -/

-- For four speeds a progression means that `v₂, v₃, v₄` are equally spaced.
example (v : Fin 4 → ℝ) : IsProgression v ↔ v 2 - v 1 = v 3 - v 2 := by
  constructor
  · rintro ⟨a, d, h⟩
    rw [h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    norm_num
    ring
  · intro h
    refine ⟨2 * v 1 - v 2, v 2 - v 1, fun i hi => ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · norm_num; ring
    · norm_num; ring
    · norm_num; linarith

-- Such vectors are never late.
example {k : ℕ} [NeZero k] (hk : 10 ≤ k) (v : Fin k → ℝ) (hv : IsSpeeds v)
    (hp : IsProgression v) : ¬ (((k : ℝ) / (k + 1) : ℝ) : EReal) < tau v :=
  not_lt.mpr ((ap_barrier hk v hv hp).trans (EReal.coe_le_coe_iff.mpr (min_le_left _ _)))

-- For every ratio there are late vectors of eight speeds beyond it.
example (Λ : ℝ) : ∃ v : Fin 8 → ℝ, IsSpeeds v ∧ Λ < v 7 / v 0 ∧
    ((8 / 9 : ℝ) : EReal) < tau v := by
  obtain ⟨j, h1, h2⟩ := ((bonfioli_family.2.1.eventually_gt_atTop Λ).and
    (Filter.eventually_ge_atTop 1)).exists
  exact ⟨bonfioli j, (bonfioli_family.1 j h2).1, h1, (bonfioli_family.1 j h2).2⟩

-- With `j + 1 = k - m`, the runners after `j` are the `m` largest.
example (k m : ℕ) (j : Fin k) (hj : (j : ℕ) + 1 = k - m) (hm : m < k) :
    (Finset.univ.filter fun i : Fin k => j < i).card = m := by
  have := Fin.card_Ioi j
  rw [← Finset.filter_lt_eq_Ioi] at this
  omega

/-! ### Densities and shifts -/

-- `φ` is a probability density on `[0, 1]`.
example : (∀ u, 0 ≤ phi u) ∧ ∫ u in (0 : ℝ)..1, phi u = 1 := by
  constructor
  · intro u
    unfold phi
    split_ifs with h
    · have : 0 ≤ 1 - u := by linarith [h.2]
      positivity
    · exact le_rfl
  · have : ∫ u in (0 : ℝ)..1, phi u =
        ∫ u in (0 : ℝ)..1, (60 * u ^ 2 - 180 * u ^ 3 + 180 * u ^ 4 - 60 * u ^ 5) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      simp only [phi, ite_eq_left (show 0 ≤ u ∧ u ≤ 1 from hu)]
      ring
    rw [this, intervalIntegral.integral_sub, intervalIntegral.integral_add,
      intervalIntegral.integral_sub]
    · simp only [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

-- With a common start, Theorem 4.8 bounds `τ`.
example {k M r : ℕ} [NeZero k] (hk : 3 ≤ k) (hM : M ≤ k / 2) {h Q Θ : ℝ}
    (hh : h = (k : ℝ) + 1 - 2 * M) (hr : r = ⌈6 * k / h⌉₊)
    (hQ : Q = 2 * ((k : ℝ) + 1) * r ^ 2) (hΘ : Θ = 2 / (h + 3))
    (v : Fin k → ℝ) (hv₀ : v 0 = 1) (hv : StrictMono v)
    (hwin : ∀ b : ℝ, 1 ≤ b →
      (Finset.univ.filter fun i => b ≤ v i ∧ v i ≤ Q ^ 4 * b).card ≤ M) :
    tau v < (Θ : EReal) := by
  obtain ⟨t, h0, h1, h2⟩ :=
    shifted_concentration hk hM hh hr hQ hΘ v 0 hv₀ hv (fun _ _ => rfl) hwin
  have hg : IsGood v t := ⟨h0, fun i => by simpa using h2 i⟩
  refine (iInf₂_le t hg).trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
  rwa [hv₀, one_mul]

-- Merging for `k = 6`: `v₆ ≥ 21⁵ v₁` gives `τ(v) ≤ 95/66 + 1/42`.
example (v : Fin 6 → ℝ) (hv : IsSpeeds v) (h : 21 ^ 5 * v 0 ≤ v 5) :
    tau v ≤ ((95 / 66 + 1 / 42 : ℝ) : EReal) := by
  have := merging (n := 5) v hv (by norm_num at h ⊢; exact h)
  rw [S_five.1, ← EReal.coe_add] at this
  norm_num at this ⊢
  exact this

end Audit
