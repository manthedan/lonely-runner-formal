module

public import Mathlib

/-!
# Missing lifts in a cyclic row (Lemma 3)

Number the lifts by following the cycle from any occupied lift. Missing edges
of the same parity form a matching. A single parity choice for the whole
cycle suffices, including when the modulus is one or two.
-/

@[expose] public section

namespace EvenCubes

open Finset

variable {q : ℕ} [NeZero q] {S M : Finset (ZMod q)}

/-- An edge starts at a missing lift and ends at its successor. Translation
is injective, so disjointness of all starts from all ends is sufficient. -/
def LiftMatching (S M : Finset (ZMod q)) : Prop :=
  M ⊆ Sᶜ ∧ Disjoint M (M.image fun r ↦ r + 1)

private theorem successor_val {a r : ZMod q} (ha : a ∈ S) (hr : r + 1 ∉ S) :
    (r + 1 - a).val = (r - a).val + 1 := by
  have hlt := ZMod.val_lt (r - a)
  have hpos : 0 < (r + 1 - a).val :=
    ZMod.val_pos.mpr (sub_ne_zero.mpr (fun h ↦ hr (h.symm ▸ ha)))
  have he : (r + 1 - a).val = ((r - a).val + 1) % q := by
    rw [show r + 1 - a = r - a + 1 by abel, ZMod.val_add, ZMod.val_one_eq_one_mod,
      Nat.add_mod_mod]
  rw [he] at hpos ⊢
  apply Nat.mod_eq_of_lt
  by_contra! h
  rw [show (r - a).val + 1 = q by omega, Nat.mod_self] at hpos
  omega

private theorem parity_matching {a : ZMod q} (ha : a ∈ S) (p : ℕ → Prop)
    [DecidablePred p] (hp : ∀ i, p i → ¬p (i + 1)) :
    LiftMatching S (Sᶜ.filter fun r ↦ p (r - a).val) := by
  refine ⟨filter_subset _ _, disjoint_left.mpr ?_⟩
  intro x hx hx'
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hx'
  obtain ⟨hne, hpx⟩ := mem_filter.mp hx
  rw [successor_val ha (mem_compl.mp hne)] at hpx
  exact hp _ (mem_filter.mp hr).2 hpx

/-- At least half the missing edges, rounded upwards, can be chosen. -/
theorem exists_lift_matching (hS : S.Nonempty) :
    ∃ M, LiftMatching S M ∧ (q - S.card + 1) / 2 ≤ M.card := by
  obtain ⟨a, ha⟩ := hS
  have h := card_filter_add_card_filter_not (s := Sᶜ) (fun r ↦ (r - a).val % 2 = 0)
  rw [card_compl, ZMod.card] at h
  by_cases he : (q - S.card + 1) / 2 ≤ (Sᶜ.filter fun r ↦ (r - a).val % 2 = 0).card
  · exact ⟨_, parity_matching ha (fun i ↦ i % 2 = 0) (by intros; omega), he⟩
  · exact ⟨_, parity_matching ha (fun i ↦ ¬i % 2 = 0) (by intros; omega), by omega⟩

/-- The missing-edge inequality (4) after subtracting the prefix baseline. -/
structure LiftWeights (S : Finset (ZMod q)) (h e : ZMod q → ℝ) : Prop where
  occupied : S.Nonempty
  holes : ∀ r, 0 ≤ h r
  deletions : ∀ r, 0 ≤ e r
  missing : ∀ r ∉ S, 1 ≤ h r + h (r + 1) + e r

variable {h e : ZMod q → ℝ}

/-- On a matching, each hole and deletion is charged at most once. -/
theorem LiftMatching.card_le (hM : LiftMatching S M) (w : LiftWeights S h e) :
    (M.card : ℝ) ≤ (∑ r, h r) + ∑ r, e r := by
  calc
    (M.card : ℝ) = ∑ _r ∈ M, (1 : ℝ) := by simp
    _ ≤ ∑ r ∈ M, (h r + h (r + 1) + e r) := by
      exact sum_le_sum fun r hr ↦ w.missing r (mem_compl.mp (hM.1 hr))
    _ = (∑ r ∈ M ∪ M.image (fun r ↦ r + 1), h r) + ∑ r ∈ M, e r := by
      rw [sum_add_distrib, sum_add_distrib, sum_union hM.2,
        sum_image (fun _ _ _ _ hxy ↦ add_right_cancel hxy)]
    _ ≤ _ := add_le_add
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ ↦ w.holes r)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ ↦ w.deletions r)

theorem LiftWeights.row_bound (w : LiftWeights S h e) :
    (↑((q - S.card + 1) / 2) : ℝ) ≤ (∑ r, h r) + ∑ r, e r := by
  obtain ⟨M, hM, hcard⟩ := exists_lift_matching w.occupied
  exact le_trans (Nat.cast_le.mpr hcard) (hM.card_le w)

omit [NeZero q] in
/-- The single unit of slack in the sum of the three support sizes is
absorbed by rounding up to integral numbers of edges. -/
theorem three_row_rounding (s : Fin 3 → ℕ) (hs : ∑ i, s i ≤ q + 1) :
    q ≤ ∑ i, (q - s i + 1) / 2 := by
  rw [Fin.sum_univ_three] at hs ⊢
  omega

/-- The matching estimate over the three rows of a primitive triple.
The rows may repeat. -/
theorem three_row_weight_bound {A : Fin 3 → Finset (ZMod q)} {H E : Fin 3 → ZMod q → ℝ}
    (w : ∀ i, LiftWeights (A i) (H i) (E i)) (hs : ∑ i, (A i).card ≤ q + 1) :
    (q : ℝ) ≤ ∑ i, ((∑ r, H i r) + ∑ r, E i r) := by
  have hr := Nat.cast_le (α := ℝ) |>.mpr (three_row_rounding (fun i ↦ (A i).card) hs)
  rw [Nat.cast_sum] at hr
  exact le_trans hr (sum_le_sum fun i _ ↦ (w i).row_bound)

/-- Equation (1) in the periodic case when all three profile values are
positive. The row hypothesis is the upper bound before truncation, scaled
by the number of lifts. -/
theorem three_row_profile_bound {A : Fin 3 → Finset (ZMod q)} {H E : Fin 3 → ZMod q → ℝ}
    (w : ∀ i, LiftWeights (A i) (H i) (E i)) (hs : ∑ i, (A i).card ≤ q + 1)
    (f : Fin 3 → ℝ) (hf : ∀ i, (q : ℝ) * f i ≤
      q - 2 * ((∑ r, H i r) + ∑ r, E i r)) : ∑ i, f i ≤ 1 := by
  have hsum := sum_le_sum (s := univ) (fun i _ ↦ hf i)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  apply le_of_mul_le_mul_left _ hq
  push_cast at hsum
  linarith [three_row_weight_bound w hs]

omit [NeZero q] in
/-- Equation (2) makes the cyclic step `n/g` invertible on the lift indices. -/
theorem lift_step_unit {g n : ℕ} (hg : 0 < g) (hgn : g ∣ n)
    (h : Nat.gcd n (g * q) = g) : IsUnit ((n / g : ℕ) : ZMod q) := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hgn, h, mul_one]

/-- Reindex the lift cycle by any invertible step, in particular the step
obtained from `lift_step_unit`. -/
theorem lift_weight_bound_of_unit {u : ZMod q} (hu : IsUnit u)
    (hS : S.Nonempty) (hh : ∀ r, 0 ≤ h r) (he : ∀ r, 0 ≤ e r)
    (hm : ∀ r ∉ S, 1 ≤ h r + h (r + u) + e r) :
    (↑((q - S.card + 1) / 2) : ℝ) ≤ (∑ r, h r) + ∑ r, e r := by
  obtain ⟨v, rfl⟩ := hu
  let σ := v.mulLeft
  have w : LiftWeights (S.map σ.symm.toEmbedding) (h ∘ σ) (e ∘ σ) := by
    refine ⟨hS.map, fun r ↦ hh _, fun r ↦ he _, ?_⟩
    intro r hr
    have hs : σ r ∉ S := by
      intro hsr
      exact hr (mem_map.mpr ⟨σ r, hsr, σ.symm_apply_apply r⟩)
    have hσ : σ (r + 1) = σ r + (v : ZMod q) := by
      change (v : ZMod q) * (r + 1) = (v : ZMod q) * r + (v : ZMod q)
      rw [mul_add, mul_one]
    simpa only [Function.comp_apply, hσ] using hm (σ r) hs
  have hw := w.row_bound
  simp only [card_map, Function.comp_apply, Equiv.sum_comp σ] at hw
  exact hw

end EvenCubes
