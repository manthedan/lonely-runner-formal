module

public import DoubleGap.ArithShift

@[expose] public section

/-!
Combining exceptional sets.  For each prime power, choose a single translation
with small cost.  Differences of the assigned indicators and their translates
are orthogonal to all later increments.
-/

open MeasureTheory
noncomputable section
namespace LonelyRunner.DoubleGap.CommonShift

def invariant (V : Finset ℕ) (F : SF) : Prop :=
  ∀ z : UnitAddCircle, (∀ v ∈ V, v • z = 0) → ∀ t, F (t + z) = F t

theorem inv_subset {A B : Finset ℕ} {F : SF} (h : A ⊆ B) (hF : invariant A F) :
    invariant B F :=
  fun z hz => hF z fun v hv => hz v (h hv)

theorem inv_cov (n : ℝ) (V : Finset ℕ) : invariant V (cov n V) := by
  intro z hz t
  rw [cov_apply, cov_apply, X_invariant n hz]

theorem cov_zero {n : ℝ} {V : Finset ℕ} {t} (h : cov n V t = 0) :
    X n V t = 0 := by
  rcases X_int n V t with h0 | h1
  · exact h0
  rw [cov_apply, min_eq_left h1] at h
  norm_num at h

theorem diff_int {A B : Finset ℕ} (n : ℝ) (hs : B ⊆ A) (t) :
    (cov n A - cov n B) t = 0 ∨ (cov n A - cov n B) t = 1 := by
  rw [sub_apply]
  rcases cov_int n A t with h | h <;> rcases cov_int n B t with k | k <;>
    first | solve | simp [h, k] | linarith [cov_mono n hs t]

theorem diff_le (n : ℝ) (Q : ℕ) (V : Finset ℕ) (t) :
    (cov n V - cov n (mult Q V)) t ≤ X n (exc Q V) t := by
  have h := split_X n Q V t
  rw [sub_apply]
  rcases cov_int n (mult Q V) t with h0 | h1
  · linarith [cov_zero h0, cov_le n V t]
  · have h2 : cov n V t ≤ 1 := min_le_left _ _
    linarith [X_nn n (exc Q V) t]

/-- The cost and energy of the accumulated translation differences. -/
def Budget (n : ℝ) (V A B : Finset ℕ) : Prop :=
  B ⊆ A ∧ ∃ F : SF, invariant A F ∧
    (∀ G : SF, invariant B G → av (G * F) = 0) ∧
    av (F*F) ≤ 2 * av (cov n A - cov n B) ∧
    av (cov n V * F) + av (cov n A - cov n B) ≤
      0.042 * (fracN n A - fracN n B) + av (surplus n V * (cov n A - cov n B))

theorem budget_refl (n : ℝ) (V A : Finset ℕ) : Budget n V A A := by
  refine ⟨Finset.Subset.refl _, 0, ?_, ?_, ?_, ?_⟩ <;> simp [invariant]

theorem budget_trans {n : ℝ} {V A B C : Finset ℕ}
    (h₁ : Budget n V A B) (h₂ : Budget n V B C) : Budget n V A C := by
  obtain ⟨hBA, F, hF, hFo, hFe, hFc⟩ := h₁
  obtain ⟨hCB, G, hG, hGo, hGe, hGc⟩ := h₂
  refine ⟨hCB.trans hBA, F+G, ?_, ?_, ?_, ?_⟩
  · intro z hz t
    rw [add_apply, add_apply, hF z hz,
      inv_subset hBA hG z hz]
  · intro R hR
    rw [mul_add, map_add, hFo R (inv_subset hCB hR), hGo R hR, zero_add]
  · have ho := hFo G hG
    rw [add_mul, mul_add, mul_add, map_add, map_add, map_add, mul_comm F G, ho]
    simp only [map_sub] at hFe hGe ⊢
    linarith
  · simp only [mul_add, mul_sub, map_add, map_sub] at hFc hGc ⊢
    linarith

theorem budget_step {n : ℝ} {p h : ℕ} {V A : Finset ℕ} (hn : 1 ≤ n)
    (hv : posSpeeds V) (hsh : ShiftBound n) (hp : p.Prime) (hh : 0 < h)
    (ha : A ⊆ V) (he : fracN n (exc (p^h) V) ≤ 0.021) :
    Budget n V A (mult (p^h) A) := by
  let Q := p^h
  let B := mult Q A
  let W := exc Q V
  let C := mult Q V
  let R := exc Q A
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hRW : R ⊆ W := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨ha (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
  have hW (v) (hw : v ∈ W) : 0 < v ∧ ¬ p^h ∣ v :=
    ⟨hv v (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
  obtain ⟨z, hz, hupper⟩ := choose_coarse (W := R) hsh hp hh hW (fun v h => hW v (hRW h))
  have hzB (v) (hb : v ∈ B) : v • z = 0 := hz v (Finset.mem_filter.mp hb).2
  have hzC (v) (hc : v ∈ C) : v • z = 0 := hz v (Finset.mem_filter.mp hc).2
  let Y := cov n A - cov n B
  have hYi : invariant A Y := by
    intro s hs t
    simp only [Y, sub_apply, inv_cov n A s hs,
      inv_subset hBA (inv_cov n B) s hs]
  have hY (t) : Y t = 0 ∨ Y t = 1 := diff_int n hBA t
  have hY0 (t) : 0 ≤ Y t := by rcases hY t with h | h <;> simp [h]
  have hYr (t) : Y t ≤ X n R t := diff_le n Q A t
  refine ⟨hBA, shift z Y - Y, ?_, ?_, ?_, ?_⟩
  · intro s hs t
    simp only [sub_apply, shift_apply, add_right_comm t s z, hYi s hs]
  · intro F hF
    rw [mul_sub, map_sub, av_mul_shift Y (hF z hzB), sub_self]
  · have hle : av ((shift z Y - Y) * (shift z Y - Y)) ≤ av (shift z Y + Y) := by
      apply av_mono
      intro t
      simp only [mul_apply, sub_apply,
        add_apply, shift_apply]
      rcases hY t with h | h <;> rcases hY (t+z) with k | k <;> norm_num [h, k]
    rw [map_add, av_shift, ← two_mul] at hle
    exact hle
  · have hYV : cov n V * Y = Y := by
      apply MeasureTheory.SimpleFunc.ext
      intro t
      rw [mul_apply]
      rcases hY t with h0 | h1
      · rw [h0, mul_zero]
      have hv1 : cov n V t ≤ 1 := min_le_left _ _
      have hb0 : 0 ≤ cov n B t := le_min zero_le_one (X_nn n B t)
      have heq : cov n V t = 1 := by
        unfold Y at h1
        rw [sub_apply] at h1
        linarith [cov_mono n ha t]
      rw [heq, one_mul]
    have hsur : av (cov n C * Y) ≤ av (surplus n V * Y) := by
      apply av_mono
      intro t
      simp only [mul_apply]
      rcases hY t with h0 | h1
      · simp [h0]
      rw [h1, mul_one, mul_one]
      have hX : 1 ≤ X n W t := h1.symm.trans_le ((hYr t).trans (X_mono n hRW t))
      have hs : X n C t + X n W t = X n V t := split_X n Q V t
      have hv1 : cov n V t ≤ 1 := min_le_left _ _
      rw [surplus, sub_apply]
      linarith [cov_le n C t]
    have hpoint : av (cov n V * shift z Y) ≤
        av (X n W * shift z (X n R) + cov n C * shift z Y) := by
      apply av_mono
      intro t
      simp only [mul_apply, add_apply, shift_apply]
      have hV : cov n V t ≤ X n W t + cov n C t := by
        have h := diff_le n Q V t
        rw [sub_apply] at h
        change cov n V t - cov n C t ≤ X n W t at h
        linarith
      refine (mul_le_mul_of_nonneg_right hV (hY0 (t+z))).trans ?_
      rw [add_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hYr (t+z)) (X_nn n W t)) _
    rw [map_add, av_mul_shift Y (inv_cov n C z hzC)] at hpoint
    have hfast : av (X n W * shift z (X n R)) ≤ 0.042 * fracN n R := by
      have h0 : 0 ≤ fracN n W := by unfold fracN; positivity
      have h1 : 0 ≤ fracN n R := by unfold fracN; positivity
      have hup : (1+1/((p:ℝ)-1)) * fracN n W ≤ 0.042 := by
        have he' : fracN n W ≤ 0.021 := he
        linarith [mul_le_mul_of_nonneg_right (prime_bound hp) h0]
      exact hupper.trans (mul_le_mul_of_nonneg_right hup h1)
    have hs : fracN n B + fracN n R = fracN n A := split_frac n Q A
    change av (cov n V * (shift z Y - Y)) + av Y ≤
        0.042 * (fracN n A - fracN n B) + av (surplus n V * Y)
    rw [mul_sub, map_sub, hYV]
    linarith

end LonelyRunner.DoubleGap.CommonShift
