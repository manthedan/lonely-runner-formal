module

public import CoprimeThirds.Moment

/-! # Eliminating outliers of small weight

The inverse-square moment turns a uniform pointwise bound into a
quadratic estimate. Below its positive fixed point the size is bounded
by a term smaller than one. -/

@[expose] public section
namespace CoprimeThirds
open Finset Filter
open scoped Topology

variable {n : ℕ} [NeZero n]

theorem small_weight_count (E : Finset (ZMod n)) {w : ℝ}
    (hw : ∀ x ∈ E, weightX n x.val ≤ w) :
    (#E : ℝ) ≤ w^2 * (Real.exp 3 * n) := by
  have h (x : ZMod n) (hx : x ∈ E) : 1 ≤ w^2 * (weightX n x.val)⁻¹ ^ 2 := by
    have hp := weightX_pos n x.val
    calc
      (1:ℝ) = (weightX n x.val)^2 * (weightX n x.val)⁻¹ ^ 2 := by
        rw [← mul_pow,mul_inv_cancel₀ hp.ne',one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (hw x hx) _) (sq_nonneg _)
  have hs := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _ => sq_nonneg _)).trans
      (inverse_square_weightX n)) (sq_nonneg _))

/-- A finite form of absorption allowing a general additive error. -/
theorem absorb_weightX (E : Finset (ZMod n)) {C t : ℝ} (hc : 0 ≤ C)
    (hsmall : (2*C)^2 * Real.exp 3 * ((#E:ℝ)/n) < 1)
    (herr : (2*C)^2 * Real.exp 3 * (t^2 * n) < 1)
    (hw : ∀ x ∈ E, weightX n x.val ≤ C * ((#E:ℝ)/n + t)) : E = ∅ := by
  by_contra hne
  have hpos : 0 < (#E : ℝ) := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp hne)
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let d := (#E:ℝ)/n
  have hcount (v : ℝ) (hv : d + t ≤ 2*v) :
      (#E:ℝ) ≤ (2*C)^2 * Real.exp 3 * (v^2 * n) := by
    have h := small_weight_count E (w := C*(2*v)) (fun x hx =>
      (hw x hx).trans (mul_le_mul_of_nonneg_left hv hc))
    convert h using 1
    ring
  rcases le_total t d with h|h
  · have hl := hcount d (by linarith only [h])
    have he : d^2 * n = d * #E := by unfold d; field_simp
    rw [he,← mul_assoc] at hl
    exact (not_lt_of_ge hl) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall hpos)
  have hl := (hcount t (by linarith only [h])).trans_lt herr
  have : #E < 1 := by exact_mod_cast hl
  exact hne (card_eq_zero.mp (by omega))

private lemma error_tends_zero :
    Tendsto (fun n : ℕ => ((n:ℝ)^(-(2/3:ℝ)))^2 * n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_mul_natCast hn'.le,
    show -(1/3:ℝ) = -(2/3:ℝ)*(↑(2:ℕ) : ℝ)+1 by norm_num,Real.rpow_add hn',Real.rpow_one]

theorem weightX_absorption (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ E : Finset (ZMod n),
      (#E:ℝ)/n < c →
      (∀ x ∈ E, weightX n x.val ≤ C * ((#E:ℝ)/n + (n:ℝ)^(-(2/3:ℝ)))) →
      E = ∅ := by
  let D := |C| + 1
  have hD : 0 < D := by unfold D; positivity
  let K := (2*D)^2 * Real.exp 3
  have hK : 0 < K := by unfold K; positivity
  refine ⟨1/K,by positivity,?_⟩
  have ht := error_tends_zero.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/K))
  filter_upwards [ht] with n hn
  intro inst E hE hw
  apply absorb_weightX E (C := D) (t := (n:ℝ)^(-(2/3:ℝ))) hD.le
  · rw [mul_comm]
    exact (lt_div_iff₀ hK).mp hE
  · rw [mul_comm]
    exact (lt_div_iff₀ hK).mp hn
  intro x hx
  exact (hw x hx).trans (mul_le_mul_of_nonneg_right
    (by unfold D; linarith [le_abs_self C]) (by positivity))

end CoprimeThirds
