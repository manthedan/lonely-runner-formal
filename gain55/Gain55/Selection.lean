module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
The selection inequality, display (30) of the paper. A subset maximizing the
edge sum minus the penalty minus `lam` times the mass pays for its vertices at
positive height. Remove the vertices above each threshold `t`, use maximality,
and integrate over `t ≥ 0`. Here `N` is the real scale of the paper.

The general form `selection_cost` allows any finite vertex type and any
nonnegative heights. `selection_cost_log` puts in the heights `log_+ (u/(N x₀))`
and the penalties `B (u/N) - E_u` of the paper.
-/

open MeasureTheory Finset
noncomputable section
namespace LonelyRunner.Gain55

variable {ι : Type*}

/-- The weighted mass `s_S`. -/
def selMass (N : ℝ) (w : ι → ℝ) (S : Finset ι) : ℝ := N⁻¹ * ∑ u ∈ S, w u

/-- The sum `𝓗_S` over ordered pairs. -/
def selEdge (N : ℝ) (w : ι → ℝ) (f : ι → ι → ℝ) (S : Finset ι) : ℝ :=
  (N^2)⁻¹ * ∑ u ∈ S, ∑ u' ∈ S, w u * w u' * f u u'

/-- The penalty `𝓑_S`. -/
def selPenalty (N : ℝ) (w pen : ι → ℝ) (S : Finset ι) : ℝ := N⁻¹ * ∑ u ∈ S, w u * pen u

/-- The objective `𝓗_S - 𝓑_S - lam * s_S`. -/
def selObjective (N lam : ℝ) (w pen : ι → ℝ) (f : ι → ι → ℝ) (S : Finset ι) : ℝ :=
  selEdge N w f S - selPenalty N w pen S - lam * selMass N w S

/-- A maximizing subset exists, since there are finitely many. -/
theorem exists_selection (N lam : ℝ) (w pen : ι → ℝ) (f : ι → ι → ℝ) (V : Finset ι) :
    ∃ S ⊆ V, ∀ U ⊆ V, selObjective N lam w pen f U ≤ selObjective N lam w pen f S := by
  obtain ⟨S,hS,h⟩ := V.powerset.exists_max_image (selObjective N lam w pen f)
    ⟨∅,empty_mem_powerset V⟩
  exact ⟨S,mem_powerset.mp hS,fun U hU => h U (mem_powerset.mpr hU)⟩

/-- Finite layer cake: integrate an inequality between tail sums over `t ≥ 0`. -/
theorem sum_mul_le_of_tails {α β : Type*} {I : Finset α} {K : Finset β}
    {a x : α → ℝ} {b y : β → ℝ} (hx : ∀ i ∈ I, 0 ≤ x i) (hy : ∀ k ∈ K, 0 ≤ y k)
    (h : ∀ t, 0 ≤ t → ∑ i ∈ I with t < x i, a i ≤ ∑ k ∈ K with t < y k, b k) :
    ∑ i ∈ I, a i * x i ≤ ∑ k ∈ K, b k * y k := by
  have int (c z : ℝ) : Integrable ((Set.Ico 0 z).indicator fun _ => c) :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const measure_Ico_lt_top.ne)
  have eval {c z : ℝ} (hz : 0 ≤ z) : ∫ t, (Set.Ico 0 z).indicator (fun _ => c) t = c*z := by
    rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le hz,
      smul_eq_mul, sub_zero, mul_comm]
  rw [← sum_congr rfl fun i hi => eval (c := a i) (hx i hi),
    ← sum_congr rfl fun k hk => eval (c := b k) (hy k hk),
    ← integral_finsetSum _ fun i _ => int (a i) (x i),
    ← integral_finsetSum _ fun k _ => int (b k) (y k)]
  refine integral_mono (integrable_finsetSum _ fun i _ => int (a i) (x i))
    (integrable_finsetSum _ fun k _ => int (b k) (y k)) fun t => ?_
  rcases lt_or_ge t 0 with ht|ht
  · simp [Set.indicator, not_le.mpr ht]
  · simpa [Set.indicator, ht, sum_filter] using h t ht

variable {N lam β : ℝ} {w pen L : ι → ℝ} {f : ι → ι → ℝ} {S V : Finset ι}

/-- Remove the vertices above height `t`. An ordered pair is lost exactly when
`t < max (L u) (L u')`. Maximality bounds the removed mass by the lost edges. -/
theorem removed_mass_le (hN : 0 < N) (hw : ∀ u ∈ V, 0 ≤ w u)
    (hpen : ∀ u ∈ V, 0 < L u → β ≤ pen u) (hS : S ⊆ V)
    (hmax : ∀ U ⊆ V, selObjective N lam w pen f U ≤ selObjective N lam w pen f S)
    {t : ℝ} (ht : 0 ≤ t) :
    (lam+β) * (N⁻¹ * ∑ u ∈ S with t < L u, w u) ≤
      (N^2)⁻¹ * ∑ q ∈ S ×ˢ S with t < max (L q.1) (L q.2), w q.1 * w q.2 * f q.1 q.2 := by
  have key := hmax (S.filter fun u => ¬ t < L u) ((filter_subset _ _).trans hS)
  have hm := sum_filter_add_sum_filter_not S (fun u => t < L u) w
  have hb := sum_filter_add_sum_filter_not S (fun u => t < L u) fun u => w u * pen u
  have he := sum_filter_add_sum_filter_not (S ×ˢ S) (fun q => t < max (L q.1) (L q.2))
    fun q => w q.1 * w q.2 * f q.1 q.2
  have hs : ((S ×ˢ S).filter fun q => ¬ t < max (L q.1) (L q.2)) =
      (S.filter fun u => ¬ t < L u) ×ˢ (S.filter fun u => ¬ t < L u) := by
    ext q
    simp only [mem_filter, mem_product, not_lt, max_le_iff]
    tauto
  have hp : β * ∑ u ∈ S with t < L u, w u ≤ ∑ u ∈ S with t < L u, w u * pen u := by
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    obtain ⟨hu,hL⟩ := mem_filter.mp hu
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hpen u (hS hu) (ht.trans_lt hL)) (hw u (hS hu))
  have hp' := mul_le_mul_of_nonneg_left hp (inv_pos.mpr hN).le
  rw [hs] at he
  simp only [selObjective, selEdge, selPenalty, selMass, ← sum_product'] at key
  rw [← hm, ← hb, ← he] at key
  linarith

/-- Display (30), with `γ = d₀/(lam+β)`. The only use of the selection is that
`S` maximizes the objective among the subsets of `V`. -/
theorem selection_cost {d₀ : ℝ} (hN : 0 < N) (hd : 0 ≤ d₀) (hden : 0 < lam+β)
    (hw : ∀ u ∈ V, 0 ≤ w u) (hL : ∀ u ∈ V, 0 ≤ L u)
    (hpen : ∀ u ∈ V, 0 < L u → β ≤ pen u) (hS : S ⊆ V)
    (hmax : ∀ U ⊆ V, selObjective N lam w pen f U ≤ selObjective N lam w pen f S) :
    d₀/N * ∑ u ∈ S, w u * L u ≤
      d₀/(lam+β)/N^2 * ∑ u ∈ S, ∑ u' ∈ S, w u * w u' * f u u' * max (L u) (L u') := by
  have h := sum_mul_le_of_tails (I := S) (K := S ×ˢ S)
    (a := fun u => (lam+β) * N⁻¹ * w u) (x := L)
    (b := fun q => (N^2)⁻¹ * (w q.1 * w q.2 * f q.1 q.2)) (y := fun q => max (L q.1) (L q.2))
    (fun u hu => hL u (hS hu))
    (fun q hq => le_max_of_le_left (hL _ (hS (mem_product.mp hq).1)))
    (fun t ht => by
      simpa only [← mul_sum, mul_assoc] using removed_mass_le hN hw hpen hS hmax ht)
  simp only [mul_assoc, ← mul_sum] at h
  rw [sum_product] at h
  have h' := mul_le_mul_of_nonneg_left h (div_nonneg hd hden.le)
  simp only [mul_assoc]
  refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq ?_)) <;> field_simp

/-- Display (30) with the heights and penalties of the paper. The vertices are
integers, `L_u = log_+ ((u/N)/x₀)` and `Π_u = B (u/N) - E_u`, where the discount
`E_u` vanishes beyond `x₀`. -/
theorem selection_cost_log {d₀ x₀ : ℝ} {B : ℝ → ℝ} {w E : ℕ → ℝ} {f : ℕ → ℕ → ℝ}
    {S V : Finset ℕ} (hN : 0 < N) (hx : 0 < x₀) (hd : 0 ≤ d₀) (hden : 0 < lam + B x₀)
    (hw : ∀ u ∈ V, 0 ≤ w u) (hB : MonotoneOn B (Set.Ici x₀))
    (hE : ∀ u ∈ V, x₀ < u/N → E u = 0) (hS : S ⊆ V)
    (hmax : ∀ U ⊆ V, selObjective N lam w (fun u => B (u/N) - E u) f U ≤
      selObjective N lam w (fun u => B (u/N) - E u) f S) :
    d₀/N * ∑ u ∈ S, w u * Real.posLog (u/N/x₀) ≤
      d₀/(lam + B x₀)/N^2 * ∑ u ∈ S, ∑ u' ∈ S,
        w u * w u' * f u u' * max (Real.posLog (u/N/x₀)) (Real.posLog (u'/N/x₀)) := by
  refine selection_cost hN hd hden hw (fun _ _ => Real.posLog_nonneg) (fun u hu h => ?_) hS hmax
  have hu' : x₀ < u/N := by
    by_contra! hle
    have h1 : (u:ℝ)/N/x₀ ≤ 1 := (div_le_one hx).mpr hle
    have h0 : 0 ≤ (u:ℝ)/N/x₀ := by positivity
    exact h.ne' ((Real.posLog_eq_zero_iff _).mpr (by rwa [abs_of_nonneg h0]))
  rw [hE u hu hu', sub_zero]
  exact hB Set.self_mem_Ici hu'.le hu'.le

end LonelyRunner.Gain55
