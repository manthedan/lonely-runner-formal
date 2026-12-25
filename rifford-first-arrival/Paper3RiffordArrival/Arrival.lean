module

public import Paper3RiffordArrival.Defs
import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Basic facts about `τ`

The infimum defining `τ(v)` is attained whenever it is finite, so `τ(v)` is a real minimum. Lower
bounds for `S_k` over integer speeds give the same bounds over real speeds.
-/

public section

namespace Paper3

/-! ### The distance to the nearest integer -/

theorem norm_coe_lt {x δ : ℝ} (n : ℤ) (h : n - δ < x) (h' : x < n + δ) :
    ‖(x : UnitAddCircle)‖ < δ := by
  rw [UnitAddCircle.norm_eq]
  exact (round_le x n).trans_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)

theorem le_norm_coe {x δ : ℝ} (n : ℤ) (h : n + δ ≤ x) (h' : x ≤ n + 1 - δ) :
    δ ≤ ‖(x : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]
  rcases le_or_gt (round x) n with hm | hm
  · have : (round x : ℝ) ≤ n := by exact_mod_cast hm
    exact le_abs.mpr (Or.inl (by linarith))
  · have : (n : ℝ) + 1 ≤ round x := by exact_mod_cast hm
    exact le_abs.mpr (Or.inr (by linarith))

theorem le_norm_of_forall {x δ : ℝ} (h : ∀ n : ℤ, δ ≤ |x - n|) : δ ≤ ‖(x : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]
  exact h _

theorem norm_le_abs_sub (x : ℝ) (n : ℤ) : ‖(x : UnitAddCircle)‖ ≤ |x - n| := by
  rw [UnitAddCircle.norm_eq]
  exact round_le x n

theorem coe_intCast_eq_zero (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

/-! ### `τ` as a minimum -/

variable {k : ℕ} [NeZero k] {v : Fin k → ℝ}

theorem tau_eq_of_isLeast {x : ℝ} (h : IsLeast (arrivals v) x) : tau v = (x : EReal) :=
  le_antisymm (iInf₂_le x h.1) (le_iInf₂ fun _ hy => EReal.coe_le_coe_iff.mpr (h.2 hy))

theorem le_tau {x : ℝ} (h : ∀ y ∈ arrivals v, x ≤ y) : (x : EReal) ≤ tau v :=
  le_iInf₂ fun y hy => EReal.coe_le_coe_iff.mpr (h y hy)

/-- The trivial bound `τ(v) ≥ 1 / (k + 1)`. -/
theorem le_of_mem_arrivals (hv : 0 < v 0) {x : ℝ} (h : x ∈ arrivals v) :
    1 / ((k : ℝ) + 1) ≤ x := by
  obtain ⟨t, ⟨ht, hc⟩, rfl⟩ := h
  by_contra! hlt
  have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  exact absurd (hc 0) (not_le.mpr (norm_coe_lt 0 (by push_cast; nlinarith [mul_pos hv ht])
    (by push_cast; linarith)))

theorem arrivals_eq_inter (hv : 0 < v 0) :
    arrivals v = Set.Ici (1 / ((k : ℝ) + 1)) ∩
      ⋂ i, {x | 1 / ((k : ℝ) + 1) ≤ ‖((v i * (x / v 0) : ℝ) : UnitAddCircle)‖} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨le_of_mem_arrivals hv h, ?_⟩
    obtain ⟨t, ⟨-, hc⟩, rfl⟩ := h
    simpa [Clear, mul_div_cancel_left₀ _ hv.ne'] using hc
  · rintro ⟨h, hc⟩
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact ⟨x / v 0, ⟨div_pos (this.trans_le h) hv, hc⟩, by field_simp⟩

theorem isClosed_arrivals (hv : 0 < v 0) : IsClosed (arrivals v) := by
  rw [arrivals_eq_inter hv]
  refine isClosed_Ici.inter (isClosed_iInter fun i => isClosed_le continuous_const ?_)
  exact continuous_norm.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop))

/-- If `v` has a good time, the infimum in (1.1) is a minimum. -/
theorem isLeast_arrivals (hv : 0 < v 0) (h : (arrivals v).Nonempty) :
    IsLeast (arrivals v) (sInf (arrivals v)) :=
  have hb : BddBelow (arrivals v) := ⟨_, fun _ => le_of_mem_arrivals hv⟩
  ⟨(isClosed_arrivals hv).csInf_mem h hb, fun _ hx => csInf_le hb hx⟩

/-- If `v` has a good time, `τ(v)` is the real infimum of the arrival times. -/
theorem tau_eq_sInf (hv : 0 < v 0) (h : (arrivals v).Nonempty) :
    tau v = ((sInf (arrivals v) : ℝ) : EReal) :=
  tau_eq_of_isLeast (isLeast_arrivals hv h)

open Pointwise in
/-- Equation (1.1) as printed: if `v` has a good time, `τ(v) = v₁ · inf {t : t is a good time}`. -/
theorem tau_eq_mul_sInf (hv : 0 < v 0) (h : ∃ t, IsGood v t) :
    tau v = ((v 0 * sInf {t | IsGood v t} : ℝ) : EReal) := by
  have e : arrivals v = v 0 • {t | IsGood v t} := by
    ext x
    simp only [arrivals, Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul, eq_comm]
  obtain ⟨t, ht⟩ := h
  rw [tau_eq_sInf hv ⟨_, t, ht, rfl⟩, e, Real.sInf_smul_of_nonneg hv.le, smul_eq_mul]

/-- A strict lower bound for every good time is a strict lower bound for `τ(v)`. -/
theorem lt_tau (hv : 0 < v 0) {c : ℝ} (h : ∀ x ∈ arrivals v, c < x) : (c : EReal) < tau v := by
  rcases (arrivals v).eq_empty_or_nonempty with he | hne
  · simp [tau, he]
  · rw [tau_eq_sInf hv hne]
    exact EReal.coe_lt_coe_iff.mpr (h _ (isLeast_arrivals hv hne).1)

/-- `τ` does not change when all speeds are multiplied by the same factor. -/
theorem arrivals_const_mul {c : ℝ} (hc : 0 < c) (v : Fin k → ℝ) :
    arrivals (fun i => c * v i) = arrivals v := by
  ext x
  constructor
  · rintro ⟨t, ⟨ht, h⟩, rfl⟩
    refine ⟨c * t, ⟨by positivity, fun i => ?_⟩, by ring⟩
    have := h i
    rwa [show c * v i * t = v i * (c * t) by ring] at this
  · rintro ⟨t, ⟨ht, h⟩, rfl⟩
    refine ⟨t / c, ⟨by positivity, fun i => ?_⟩, by field_simp⟩
    rw [show c * v i * (t / c) = v i * t by field_simp]
    exact h i

/-! ### Suprema -/

theorem tau_le_S (h : IsSpeeds v) : tau v ≤ S k := le_iSup₂ (f := fun v _ => tau v) v h

theorem tau_le_SInt {v : Fin k → ℕ} (h : IsSpeeds fun i => (v i : ℝ)) :
    tau (fun i => (v i : ℝ)) ≤ SInt k :=
  le_iSup₂ (f := fun (v : Fin k → ℕ) (_ : IsSpeeds fun i => (v i : ℝ)) => tau fun i => (v i : ℝ)) v h

variable (k) in
theorem SInt_le_S : SInt k ≤ S k := iSup₂_le fun _ h => tau_le_S h

end Paper3
