module

public import Gain55.LogComparison
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
The sum–integral comparison leading to (33). Work directly on the finite selected
set of distinct positive integers. Only divisors appearing there need be retained
in a nonnegative expansion. All regularity hypotheses are on the open half-line.
-/

open MeasureTheory Finset
namespace LonelyRunner.Gain55

/-- For each positive multiple k of d, use the interval ((k-d)/N, k/N].
These intervals are disjoint even when consecutive multiples occur. -/
theorem sum_multiples_le_integral {S : Finset ℕ} {d : ℕ} {N : ℝ} {f : ℝ → ℝ}
    (hN : 0 < N) (hd : 0 < d) (hS : ∀ k ∈ S, 0 < k ∧ d ∣ k)
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x) (hmono : AntitoneOn f (Set.Ioi 0))
    (hint : IntegrableOn f (Set.Ioi 0)) :
    ∑ k ∈ S, f (k/N) ≤ N / d * ∫ x in Set.Ioi (0 : ℝ), f x := by
  let I (k : ℕ) := Set.Ioc (((k:ℝ)-d)/N) ((k:ℝ)/N)
  have hsub (k : ℕ) (hk : k ∈ S) : I k ⊆ Set.Ioi 0 := by
    have hdk : (d:ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd (hS k hk).1 (hS k hk).2
    exact fun _ hx => lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hdk) hN.le) hx.1
  have sep {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (h : i < j) : Disjoint (I i) (I j) := by
    have hdij := Nat.le_of_dvd (Nat.sub_pos_of_lt h)
      (Nat.dvd_sub (hS j hj).2 (hS i hi).2)
    apply Set.Ioc_disjoint_Ioc_of_le
    apply div_le_div_of_nonneg_right _ hN.le
    rw [le_sub_iff_add_le]
    exact_mod_cast (show i + d ≤ j by omega)
  have disj : (S : Set ℕ).PairwiseDisjoint I := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact sep hi hj h
    · exact (sep hj hi h).symm
  have localBound (k : ℕ) (hk : k ∈ S) :
      (d:ℝ)/N * f (k/N) ≤ ∫ x in I k, f x := by
    have hr : (k:ℝ)/N ∈ Set.Ioi 0 := div_pos (by exact_mod_cast (hS k hk).1) hN
    have h : ((k:ℝ)-d)/N ≤ (k:ℝ)/N :=
      div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hN.le
    calc
      _ = ∫ _ in I k, f (k/N) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le h, smul_eq_mul]
        ring
      _ ≤ _ := setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
        (hint.mono_set (hsub k hk)) measurableSet_Ioc
        (fun _ hx => hmono (hsub k hk hx) hr hx.2)
  have hall : (⋃ k ∈ S, I k) ⊆ Set.Ioi 0 :=
    Set.iUnion_subset fun k => Set.iUnion_subset fun hk => hsub k hk
  have key : (d:ℝ)/N * ∑ k ∈ S, f (k/N) ≤ ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [mul_sum]
    apply (sum_le_sum localBound).trans
    rw [← integral_biUnion_finset S (s := I) (fun _ _ => measurableSet_Ioc)
      disj (fun k hk => hint.mono_set (hsub k hk))]
    exact setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi hpos)
      (Filter.Eventually.of_forall fun _ => @hall _)
  rw [← inv_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
  exact key

/-- Each indicator of divisibility in a finite majorant can be replaced by its
density inside the integral. The index type may encode repeated divisors. -/
theorem divisor_sum_le_integral {ι : Type*} {S : Finset ℕ} {N : ℝ} {D : Finset ι}
    {d : ι → ℕ} {A : ι → ℝ → ℝ}
    (hN : 0 < N) (hS : ∀ k ∈ S, 0 < k) (hd : ∀ i ∈ D, 0 < d i)
    (hpos : ∀ i ∈ D, ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ A i x)
    (hmono : ∀ i ∈ D, AntitoneOn (A i) (Set.Ioi 0))
    (hint : ∀ i ∈ D, IntegrableOn (A i) (Set.Ioi 0)) :
    (∑ k ∈ S, ∑ i ∈ D with d i ∣ k, A i (k/N)) ≤
      N * ∫ x in Set.Ioi (0 : ℝ), ∑ i ∈ D, A i x / d i := by
  simp only [sum_filter]
  rw [sum_comm, integral_finsetSum D (f := fun i x => A i x / d i)
    (fun i hi => Integrable.div_const (hint i hi) _), mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter (fun k => d i ∣ k) (fun k => A i (k/N)), integral_div, mul_div_assoc',
    ← div_mul_eq_mul_div]
  exact sum_multiples_le_integral hN (hd i hi)
    (fun k hk => ⟨hS k (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩)
    (hpos i hi) (hmono i hi) (hint i hi)

/-- The finite form of (33) from a pointwise divisor expansion and its
integrated density bound. The chosen integers may be arbitrarily large. -/
theorem log_comparison_of_divisors {ι : Type*} {S P : Finset ℕ} {N Z : ℝ}
    {w h V : ℕ → ℝ} {D : Finset ι} {d : ι → ℕ} {A : ι → ℝ → ℝ}
    (hN : 0 < N) (hZ : 0 < Z) (hs : 0 < selMass N w S)
    (hV : ∀ p ∈ P, 0 < V p) (hw : ∀ k ∈ S, w k ∈ Set.Icc (0:ℝ) 1)
    (hS : ∀ k ∈ S, 0 < k) (hd : ∀ i ∈ D, 0 < d i)
    (hpos : ∀ i ∈ D, ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ A i x)
    (hmono : ∀ i ∈ D, AntitoneOn (A i) (Set.Ioi 0))
    (hint : ∀ i ∈ D, IntegrableOn (A i) (Set.Ioi 0))
    (hexpand : ∀ k ∈ S, Real.exp (h k) ≤ ∑ i ∈ D with d i ∣ k, A i (k/N))
    (hdensity : (∫ x in Set.Ioi (0 : ℝ), ∑ i ∈ D, A i x / d i) ≤ Z * ∏ p ∈ P, V p) :
    selMass N (fun k => w k * h k) S ≤
      selMass N w S * Real.log (Z / selMass N w S) +
      selMass N w S * ∑ p ∈ P, Real.log (V p) := by
  apply log_comparison S P w h V N Z hN hZ hs hV hw
  rw [mul_assoc]
  exact (sum_le_sum hexpand).trans
    ((divisor_sum_le_integral hN hS hd hpos hmono hint).trans
      (mul_le_mul_of_nonneg_left hdensity hN.le))

end LonelyRunner.Gain55
