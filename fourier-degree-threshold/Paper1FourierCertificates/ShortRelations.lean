module

public import Paper1FourierCertificates.SparseExtension
import Mathlib.Data.Finset.Sort

/-! # Corollary 1.4: short relations in large counterexamples

Section 5.6 applies Theorem 5.5 with `m = ⌈(1/2 + ξ/2) k⌉` core speeds, the other `k - m` speeds as
additional ones, and all radii equal to `1 / (k + 1)`. If the shifts `φ` have no strictly lonely time,
every set of `m` coordinates supports a short relation, so there are at least `k - m + 1` linearly
independent short relations. -/

@[expose] public section
noncomputable section

namespace Paper1

open Finset Filter
open scoped ENNReal Topology

/-- `(1 + ξ/2) m / log m ≤ (1/2 + ξ) k / log k` for `m = ⌈(1/2 + ξ/2) k⌉` and large `k`: (5.13). -/
theorem relation_length_le {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) {k m : ℕ}
    (hk : 20 / ξ ≤ k) (hL : 16 / ξ ≤ Real.log k) (h1 : (k : ℝ) / 2 ≤ m)
    (h2 : (m : ℝ) ≤ (1 / 2 + ξ / 2) * k + 1) :
    (1 + ξ / 2) * (m / Real.log m) ≤ (1 / 2 + ξ) * (k / Real.log k) := by
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hLk : (16 : ℝ) ≤ ξ * Real.log k := by rwa [div_le_iff₀' hξ] at hL
  have hkξ : (20 : ℝ) ≤ ξ * k := by rwa [div_le_iff₀' hξ] at hk
  have hL0 : 0 < Real.log k := lt_of_lt_of_le (by positivity) hL
  have hLm : Real.log k - 1 ≤ Real.log m := by
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_div hk0.ne' two_ne_zero] at h3
    linarith
  have hL1 : 0 < Real.log k - 1 := by nlinarith
  have h3 : (m : ℝ) / Real.log m ≤ ((1 / 2 + ξ / 2) * k + 1) / (Real.log k - 1) :=
    div_le_div₀ (by positivity) h2 hL1 hLm
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hL1 hL0]
  -- `(1 + ξ/2)(1/2 + ξ/2) = 1/2 + 3ξ/4 + ξ²/4 ≤ 1/2 + 7ξ/8`
  have h4 : (1 + ξ / 2) * ((1 / 2 + ξ / 2) * k + 1) ≤ (1 / 2 + ξ - ξ / 16) * k := by nlinarith
  have h5 : (1 / 2 + ξ - ξ / 16) * Real.log k ≤ (1 / 2 + ξ) * (Real.log k - 1) := by nlinarith
  calc (1 + ξ / 2) * ((1 / 2 + ξ / 2) * k + 1) * Real.log k
      ≤ (1 / 2 + ξ - ξ / 16) * k * Real.log k := mul_le_mul_of_nonneg_right h4 hL0.le
    _ = (1 / 2 + ξ - ξ / 16) * Real.log k * k := by ring
    _ ≤ (1 / 2 + ξ) * (Real.log k - 1) * k := mul_le_mul_of_nonneg_right h5 hk0.le
    _ = (1 / 2 + ξ) * k * (Real.log k - 1) := by ring

/-- **Corollary 1.4 (ii).** For every `0 < ξ < 1/2` there is `k₀` such that for all `k ≥ k₀` and all
positive integer speeds `v₁, …, v_k`: if for some shifts `φ` no time `t` has `‖vᵢ t + φᵢ‖ > 1 / (k + 1)`
for all `i`, then `v` satisfies at least `(1/2 - ξ) k` linearly independent integer relations of length
at most `(1/2 + ξ) k / log k` each. -/
theorem short_relations_of_not_lonely {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ v : Fin k → ℤ, (∀ i, 0 < v i) →
      (∃ φ : Fin k → ℝ, ¬ ∃ t : ℝ, ∀ i,
        1 / ((k : ℝ) + 1) < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖) →
      ∃ (N : ℕ) (w : Fin N → Fin k → ℤ), (1 / 2 - ξ) * k ≤ N ∧ LinearIndependent ℤ w ∧
        ∀ j, ∑ i, w j i * v i = 0 ∧ (l1 (w j) : ℝ) ≤ (1 / 2 + ξ) * (k / Real.log k) := by
  obtain ⟨m₃, -, h₃⟩ := exists_clear_extension 1 (ε := ξ / 2) (ς := ξ / 2) (by positivity)
    (by positivity) (by linarith)
  have hk : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨k₀, h₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (2 * m₃)).and
    ((hk.eventually_ge_atTop (20 / ξ)).and
      ((Real.tendsto_log_atTop.comp hk).eventually_ge_atTop (16 / ξ))))
  refine ⟨k₀, fun k hk v hv ⟨φ, hφ⟩ => ?_⟩
  obtain ⟨hk1, hk2, hk3⟩ := h₀ k hk
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk2
  set m := ⌈(1 / 2 + ξ / 2) * (k : ℝ)⌉₊ with hm
  have hm1 : (1 / 2 + ξ / 2) * (k : ℝ) ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ (1 / 2 + ξ / 2) * k + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hmk : m ≤ k := Nat.ceil_le.mpr (by nlinarith)
  have hmk' : (k : ℝ) / 2 ≤ m := by nlinarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hm₃ : m₃ ≤ m := by
    have h1 : ((2 * m₃ : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1
    push_cast at h1
    exact_mod_cast (by linarith : (m₃ : ℝ) ≤ m)
  have hlen := relation_length_le hξ hξ' hk2 hk3 hmk' hm2
  -- Every set `I` of `m` coordinates supports a short relation.
  have hrel (I : Finset (Fin k)) (hI : I.card = m) : ∃ w : Fin k → ℤ, w ≠ 0 ∧
      (∀ i ∉ I, w i = 0) ∧ ∑ i, w i * v i = 0 ∧
        (l1 w : ℝ) ≤ (1 / 2 + ξ) * (k / Real.log k) := by
    have hIc : Iᶜ.card = k - m := by rw [Finset.card_compl, hI, Fintype.card_fin]
    set a := I.orderEmbOfFin hI
    set b := Iᶜ.orderEmbOfFin hIc
    have ha (i : Fin k) (hi : i ∈ I) : ∃ j, a j = i := by
      have : i ∈ Set.range a := by rw [Finset.range_orderEmbOfFin]; exact hi
      exact this
    have hb (i : Fin k) (hi : i ∉ I) : ∃ j, b j = i := by
      have : i ∈ Set.range b := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (by simpa using hi)
      exact this
    by_contra! hno
    have hr0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    have hcast : ((k - m : ℕ) : ℝ) = k - m := Nat.cast_sub hmk
    obtain ⟨t, ht1, ht2⟩ := h₃ m hm₃ (fun j => v (a j)) (lt_lambda1_real_iff.mpr fun w h0 hw => by
        -- Extend `w` by zero.
        set w' : Fin k → ℤ := Function.extend a w 0 with hw'
        have h1 (j : Fin m) : w' (a j) = w j := a.injective.extend_apply w 0 j
        have h2 (i : Fin k) (hi : i ∉ Set.range a) : w' i = 0 := by
          rw [hw', Function.extend_apply' _ _ _ hi]; rfl
        have h3 : ∑ i, w' i * v i = 0 := by
          rw [← hw]
          exact (Fintype.sum_of_injective a a.injective _ _
            (fun i hi => by rw [h2 i hi, zero_mul]) fun j => by rw [h1]).symm
        have h4 : l1 w' = l1 w :=
          (Fintype.sum_of_injective a a.injective _ _
            (fun i hi => by rw [h2 i hi, Int.natAbs_zero]) fun j => by rw [h1]).symm
        have h5 := hno w' (fun h => h0 (funext fun j => by rw [← h1, h]; rfl))
          (fun i hi => h2 i fun ⟨j, hj⟩ => hi (hj ▸ I.orderEmbOfFin_mem hI j)) h3
        rw [h4] at h5
        exact hlen.trans_lt h5)
      (fun _ => 1 / ((k : ℝ) + 1)) (fun _ => ⟨hr0, by
        have : (m : ℝ) ≤ k := by exact_mod_cast hmk
        exact one_div_le_one_div_of_le hm0 (by linarith)⟩)
      (fun j => φ (a j)) (k - m) (by rw [hcast]; linarith) (fun j => v (b j)) (fun j => hv _)
      (fun _ => 1 / ((k : ℝ) + 1)) (fun _ => hr0) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast,
          mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith) (fun j => φ (b j))
    refine hφ ⟨t, fun i => ?_⟩
    by_cases hi : i ∈ I
    · obtain ⟨j, rfl⟩ := ha i hi; exact ht1 j
    · obtain ⟨j, rfl⟩ := hb i hi; exact ht2 j
  obtain ⟨w, hw, hind⟩ := exists_independent
    (𝒲 := {w : Fin k → ℤ | w ≠ 0 ∧ ∑ i, w i * v i = 0 ∧
      (l1 w : ℝ) ≤ (1 / 2 + ξ) * (k / Real.log k)}) (fun w h => h.1) (k - m + 1) fun K hK => by
    obtain ⟨I, hIK, hI⟩ := Finset.exists_subset_card_eq (s := Kᶜ) (n := m) (by
      rw [Finset.card_compl, Fintype.card_fin]; omega)
    obtain ⟨w, h0, h1, h2, h3⟩ := hrel I hI
    exact ⟨w, ⟨h0, h2, h3⟩, fun i hi => h1 i fun h => (Finset.mem_compl.mp (hIK h)) hi⟩
  refine ⟨k - m + 1, w, ?_, hind, fun j => (hw j).2⟩
  rw [Nat.cast_add, Nat.cast_sub hmk, Nat.cast_one]
  nlinarith

/-- **Corollary 1.4 (i).** For every `0 < ξ < 1/2` there is `k₀` such that for all `k ≥ k₀` and all
positive integer speeds `v₁, …, v_k` with `λ₁(v) > (1/2 + ξ) k / log k`, every `φ` has a time `t` with
`‖vᵢ t + φᵢ‖ > 1 / (k + 1)` for all `i`. The hypothesis is an inequality of extended reals. -/
theorem lonely_of_lambda1 {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ v : Fin k → ℤ, (∀ i, 0 < v i) →
      (((1 / 2 + ξ) * (k / Real.log k) : ℝ) : EReal) < ((lambda1 v : ℝ≥0∞) : EReal) →
      ∀ φ : Fin k → ℝ, ∃ t : ℝ, ∀ i,
        1 / ((k : ℝ) + 1) < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖ := by
  obtain ⟨k₀, h₀⟩ := short_relations_of_not_lonely hξ hξ'
  refine ⟨max k₀ 1, fun k hk v hv hl φ => ?_⟩
  by_contra hno
  obtain ⟨N, w, hN, hind, hw⟩ := h₀ k ((le_max_left _ _).trans hk) v hv ⟨φ, hno⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith) hN
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := hw ⟨0, hN0⟩
  exact absurd (lt_lambda1_real_iff.mp hl _ (hind.ne_zero ⟨0, hN0⟩) h1) (not_lt.mpr h2)

/-- **Corollary 1.4** (shifted lonely runners: short relations in large counterexamples), both parts
with one `k₀(ξ)`. -/
theorem shifted_lonely_runners {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ v : Fin k → ℤ, (∀ i, 0 < v i) →
      ((((1 / 2 + ξ) * (k / Real.log k) : ℝ) : EReal) < ((lambda1 v : ℝ≥0∞) : EReal) →
        ∀ φ : Fin k → ℝ, ∃ t : ℝ, ∀ i,
          1 / ((k : ℝ) + 1) < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖) ∧
      ((∃ φ : Fin k → ℝ, ¬ ∃ t : ℝ, ∀ i,
          1 / ((k : ℝ) + 1) < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖) →
        ∃ (N : ℕ) (w : Fin N → Fin k → ℤ), (1 / 2 - ξ) * k ≤ N ∧ LinearIndependent ℤ w ∧
          ∀ j, ∑ i, w j i * v i = 0 ∧ (l1 (w j) : ℝ) ≤ (1 / 2 + ξ) * (k / Real.log k)) := by
  obtain ⟨k₁, h₁⟩ := lonely_of_lambda1 hξ hξ'
  obtain ⟨k₂, h₂⟩ := short_relations_of_not_lonely hξ hξ'
  exact ⟨max k₁ k₂, fun k hk v hv => ⟨h₁ k ((le_max_left _ _).trans hk) v hv,
    h₂ k ((le_max_right _ _).trans hk) v hv⟩⟩

end Paper1
