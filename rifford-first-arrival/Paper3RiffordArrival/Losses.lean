module

public import Paper3RiffordArrival.Fragment
import Paper3RiffordArrival.Barrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The losses and the pair inequality

Steps 1 and 2 of the proof of Theorem 1.5. The time is sampled on `[0, 1]` with density `φ`. First the
interval `[0, c)` is removed, then the returns of the runners of speeds `y 1, y 2, …` in this order;
`remaining δ c y j` is the density after step `j` and `loss δ c y j` is the mass removed in step `j`. A
runner that never returns gets speed `0`, for which `hits δ 0` is empty.
-/

@[expose] public section
noncomputable section

namespace Paper3

open MeasureTheory Set

/-- The density that survives the initial cut and the removal of the first `j` runners. -/
def remaining (δ c : ℝ) (y : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => (Ici c).indicator phi
  | j + 1 => (hits δ (y (j + 1)))ᶜ.indicator (remaining δ c y j)

/-- The mass removed in step `j`. -/
def loss (δ c : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => ∫ u in (0 : ℝ)..c, phi u
  | j + 1 => ∫ u in hits δ (y (j + 1)), remaining δ c y j u

theorem hits_zero {δ : ℝ} (hδ : δ ≤ 1) : hits δ 0 = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro u ⟨j, hj, h⟩
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [zero_mul, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at h
  linarith

variable {δ c : ℝ} {y : ℕ → ℝ}

theorem rise_remaining (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hy : ∀ j, 0 ≤ y j) (j : ℕ) :
    Rise (remaining δ c y j)
      (21 / 10 + ∑ l ∈ Finset.range j, y (l + 1) / (2 * δ) * loss δ c y (l + 1)) := by
  induction j with
  | zero => simpa [remaining] using rise_phi.initial c
  | succ j ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    rcases (hy (j + 1)).eq_or_lt with h | h
    · rw [remaining, ← h, hits_zero (by linarith)]
      simpa using ih
    · exact ih.removeHits hδ hδ' h

theorem remaining_nonneg (j : ℕ) (u : ℝ) : 0 ≤ remaining δ c y j u := by
  induction j generalizing u with
  | zero => exact indicator_nonneg (fun u _ => phi_nonneg u) u
  | succ j ih => exact indicator_nonneg (fun u _ => ih u) u

theorem remaining_succ_le (j : ℕ) (u : ℝ) : remaining δ c y (j + 1) u ≤ remaining δ c y j u :=
  indicator_le_self' (fun u _ => remaining_nonneg j u) u

theorem remaining_anti {i j : ℕ} (h : j ≤ i) (u : ℝ) :
    remaining δ c y i u ≤ remaining δ c y j u := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (remaining_succ_le _ u).trans ih

theorem remaining_le_phi (j : ℕ) (u : ℝ) : remaining δ c y j u ≤ phi u :=
  (remaining_anti (Nat.zero_le j) u).trans (indicator_le_self' (fun u _ => phi_nonneg u) u)

theorem of_remaining_ne_zero {j : ℕ} {u : ℝ} (h : remaining δ c y j u ≠ 0) :
    c ≤ u ∧ ∀ l < j, u ∉ hits δ (y (l + 1)) := by
  induction j with
  | zero => exact ⟨mem_of_indicator_ne_zero h, fun l hl => absurd hl l.not_lt_zero⟩
  | succ j ih =>
    have h1 : u ∈ (hits δ (y (j + 1)))ᶜ := mem_of_indicator_ne_zero h
    rw [remaining, indicator_of_mem h1] at h
    refine ⟨(ih h).1, fun l hl => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h2 | rfl
    · exact (ih h).2 l h2
    · exact h1

theorem integral_phi_univ : ∫ u, phi u = 1 := by
  rw [← integral_phi, intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hu
  exact hu.elim phi_of_nonpos fun h => phi_of_one_le h.le

/-- The surviving mass is `1` minus the sum of the losses. -/
theorem integral_remaining (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hy : ∀ j, 0 ≤ y j)
    (j : ℕ) : ∫ u, remaining δ c y j u = 1 - ∑ l ∈ Finset.range (j + 1), loss δ c y l := by
  induction j with
  | zero =>
    rw [Finset.sum_range_one, loss, remaining, integral_indicator measurableSet_Ici,
      integral_Ici_eq_integral_Ioi, ← integral_phi_univ,
      ← intervalIntegral.integral_Iic_sub_Iic integrable_phi.integrableOn
        integrable_phi.integrableOn, ← intervalIntegral.integral_Iic_add_Ioi
        integrable_phi.integrableOn integrable_phi.integrableOn (b := c)]
    have : ∫ u in Iic 0, phi u = 0 := setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
      phi_of_nonpos hu
    rw [this]
    ring
  | succ j ih =>
    have h := (rise_remaining (c := c) hδ hδ' hy j).integrable
    have h1 := integral_add_compl (measurableSet_hits δ (y (j + 1))) h
    rw [Finset.sum_range_succ, ← sub_sub, ← ih, remaining,
      integral_indicator (measurableSet_hits δ _).compl, loss]
    linarith

theorem loss_nonneg (hc : 0 ≤ c) (j : ℕ) : 0 ≤ loss δ c y j := by
  cases j with
  | zero => exact intervalIntegral.integral_nonneg hc fun u _ => phi_nonneg u
  | succ j => exact integral_nonneg fun u => remaining_nonneg j u

theorem exists_threshold {P : ℕ → Prop} (i : ℕ) (hP : ∀ l l', l ≤ l' → l' < i → P l' → P l) :
    ∃ q ≤ i, (∀ l < q, P l) ∧ ∀ l, q ≤ l → l < i → ¬ P l := by
  classical
  have hex : ∃ l, i ≤ l ∨ ¬ P l := ⟨i, Or.inl le_rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl le_rfl), fun l hl => ?_, fun l hl hli h => ?_⟩
  · have := Nat.find_min hex hl
    tauto
  · exact (Nat.find_spec hex).elim (fun h' => absurd (h'.trans hl) (not_le.mpr hli))
      fun h' => h' (hP _ _ hl hli h)

/-- Lemma 4.3: the loss of runner `i` is reduced by the losses at much smaller speeds. The speeds are
`y j = a j * Θ`, or `0` for a runner that does not return. -/
theorem loss_pair {a : ℕ → ℝ} {n i : ℕ} {H Θ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hc : 0 ≤ c)
    (hΘ : 0 < Θ) (hH : H * δ = 10) (ha : ∀ i < n, 0 < a i)
    (hmono : ∀ i j, i ≤ j → j < n → a i ≤ a j) (ha0 : a 0 * Θ = 1 - δ)
    (hy : ∀ j, 0 ≤ y j) (hya : ∀ j < n, y j ≤ a j * Θ) (hL0 : δ / 4 ≤ loss δ c y 0)
    (hi : i + 1 < n) (hyi : y (i + 1) = a (i + 1) * Θ) :
    loss δ c y (i + 1) ≤ 2 * δ * (1 - ∑ j ∈ Finset.range (i + 1),
      (1 - min 1 (H * (a j / a (i + 1)))) * loss δ c y j) := by
  have hai := ha (i + 1) hi
  have hy0 : 0 < y (i + 1) := by rw [hyi]; positivity
  have hH0 : 0 < H := pos_of_mul_pos_left (by rw [hH]; norm_num) hδ.le
  obtain ⟨q, hq, hq1, hq2⟩ := exists_threshold (P := fun l => H * a l < a (i + 1)) (i + 1)
    fun l l' h h' h'' => (mul_le_mul_of_nonneg_left (hmono l l' h (by omega)) hH0.le).trans_lt h''
  -- beyond the threshold the coefficients vanish
  have hsum : ∑ j ∈ Finset.range (i + 1), (1 - min 1 (H * (a j / a (i + 1)))) * loss δ c y j =
      ∑ j ∈ Finset.range q, (1 - H * (a j / a (i + 1))) * loss δ c y j := by
    refine (Finset.sum_subset_zero_on_sdiff (Finset.range_subset_range.mpr hq) (fun j hj => ?_)
      fun j hj => ?_).symm
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hj
      have h1 := not_lt.mp (hq2 j hj.2 hj.1)
      rw [min_eq_left (by rwa [← mul_div_assoc, one_le_div hai]), sub_self, zero_mul]
    · have h1 := hq1 j (Finset.mem_range.mp hj)
      rw [min_eq_right (by rw [← mul_div_assoc, div_le_one hai]; exact h1.le)]
  rw [hsum]
  have hint : ∀ j, IntegrableOn (remaining δ c y j) (hits δ (y (i + 1))) := fun j =>
    (rise_remaining hδ (by linarith) hy j).integrable.integrableOn
  rcases q with _ | j
  · rw [Finset.sum_range_zero, sub_zero, mul_one]
    exact (setIntegral_mono (hint i) integrable_phi.integrableOn (remaining_le_phi i)).trans
      (setIntegral_hits_phi_le hδ.le hδ' hy0)
  · have h1 : loss δ c y (i + 1) ≤ ∫ u in hits δ (y (i + 1)), remaining δ c y j u :=
      setIntegral_mono (hint i) (hint j) (remaining_anti (by omega))
    have h2 := h1.trans ((rise_remaining hδ (by linarith) hy j).setIntegral_hits_le hδ
      (by linarith) hy0)
    rw [integral_remaining hδ (by linarith) hy] at h2
    have h3 : 1 / y (i + 1) * (21 / 10 + ∑ l ∈ Finset.range j, y (l + 1) / (2 * δ) *
        loss δ c y (l + 1)) ≤ ∑ l ∈ Finset.range (j + 1), H * (a l / a (i + 1)) * loss δ c y l := by
      rw [Finset.sum_range_succ', mul_add, add_comm, Finset.mul_sum]
      have hHδ : H = 10 / δ := by field_simp; linarith
      refine add_le_add (Finset.sum_le_sum fun l hl => ?_) ?_
      · rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (loss_nonneg hc _)
        have h4 := hya (l + 1) (by have := Finset.mem_range.mp hl; omega)
        have h5 := ha (l + 1) (by have := Finset.mem_range.mp hl; omega)
        calc 1 / y (i + 1) * (y (l + 1) / (2 * δ))
            ≤ 1 / y (i + 1) * (a (l + 1) * Θ / (2 * δ)) := by gcongr
          _ = 1 / (2 * δ) * (a (l + 1) / a (i + 1)) := by rw [hyi]; field_simp
          _ ≤ H * (a (l + 1) / a (i + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [hHδ, div_le_div_iff₀ (by positivity) hδ]
              linarith
      · have h4 := ha 0 (by omega)
        calc 1 / y (i + 1) * (21 / 10) = 21 / 10 / (1 - δ) * (a 0 / a (i + 1)) := by
              rw [hyi, ← ha0]; field_simp
          _ ≤ H * (δ / 4) * (a 0 / a (i + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [div_le_iff₀ (by linarith), ← mul_div_assoc, hH]
              linarith
          _ = H * (a 0 / a (i + 1)) * (δ / 4) := by ring
          _ ≤ _ := by gcongr
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * δ by positivity)
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
    refine h2.trans ?_
    have h5 : 2 * δ / y (i + 1) = 2 * δ * (1 / y (i + 1)) := by ring
    rw [h5]
    linarith

end Paper3
