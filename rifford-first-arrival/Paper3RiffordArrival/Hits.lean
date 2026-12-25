module

public import Paper3RiffordArrival.Quadrature
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The returns of one runner

For `y > 0` the set `hits δ y` consists of the times `u` at which a runner of speed `y` is within `δ`
of its starting point during a return visit, so the initial departure is not counted. It is the
disjoint union of the intervals `hit δ y j = ((j + 1 - δ) / y, (j + 1 + δ) / y)`, `j : ℕ`. The
substitution `u = (j + e) / y` turns an integral over `hits δ y` into the sums of Lemma 4.1. This is
equation (4.6).
-/

@[expose] public section
noncomputable section

namespace Paper3

open MeasureTheory Set

/-- The times at which a runner of speed `y` is within `δ` of its start on a return visit. -/
def hits (δ y : ℝ) : Set ℝ := {u | ∃ j : ℤ, 1 ≤ j ∧ |y * u - j| < δ}

/-- The visit number `j + 1`. -/
def hit (δ y : ℝ) (j : ℕ) : Set ℝ := Ioo ((j + 1 - δ) / y) ((j + 1 + δ) / y)

theorem hits_comm {δ y u : ℝ} : u ∈ hits δ y ↔ y ∈ hits δ u := by
  simp only [hits, mem_ofPred_eq, mul_comm]

theorem mem_hit_iff {δ y u : ℝ} {j : ℕ} (hy : 0 < y) :
    u ∈ hit δ y j ↔ |y * u - ((j + 1 : ℕ) : ℤ)| < δ := by
  rw [hit, mem_Ioo, div_lt_iff₀ hy, lt_div_iff₀ hy, abs_lt]
  push_cast
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem hits_eq_iUnion {δ y : ℝ} (hy : 0 < y) : hits δ y = ⋃ j, hit δ y j := by
  ext u
  simp only [mem_iUnion, mem_hit_iff hy, hits, mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - 1 by omega) |>.imp fun n hn => (by
      omega : j = ((n + 1 : ℕ) : ℤ))
    exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨_, by omega, h⟩

theorem isOpen_hit (δ y : ℝ) (j : ℕ) : IsOpen (hit δ y j) := isOpen_Ioo

theorem isOpen_hits_prod (δ : ℝ) : IsOpen {p : ℝ × ℝ | p.1 ∈ hits δ p.2} := by
  have : {p : ℝ × ℝ | p.1 ∈ hits δ p.2} =
      ⋃ j : ℤ, ⋃ _ : 1 ≤ j, {p : ℝ × ℝ | |p.2 * p.1 - j| < δ} := by
    ext p
    simp [hits]
  rw [this]
  exact isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_lt (by fun_prop) continuous_const

theorem measurableSet_hits (δ y : ℝ) : MeasurableSet (hits δ y) :=
  ((isOpen_hits_prod δ).preimage (by fun_prop : Continuous fun u : ℝ => (u, y))).measurableSet

theorem disjoint_hit {δ y : ℝ} (hδ : δ ≤ 1 / 2) (hy : 0 < y) {i j : ℕ} (h : i ≠ j) :
    Disjoint (hit δ y i) (hit δ y j) := by
  wlog hij : i < j generalizing i j
  · exact (this h.symm (lt_of_le_of_ne (not_lt.mp hij) h.symm)).symm
  refine Set.disjoint_left.mpr fun u hu hu' => ?_
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have h3 := hu.2
  have h4 := hu'.1
  have h5 := (div_lt_div_iff_of_pos_right hy).mp (h4.trans h3)
  linarith

/-- After the initial departure, a runner within `δ` of its start is on a return visit. -/
theorem le_norm_of_notMem_hits {δ y u : ℝ} (h : δ ≤ y * u) (h' : u ∉ hits δ y) :
    δ ≤ ‖((y * u : ℝ) : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]
  by_contra! hlt
  refine h' ⟨round (y * u), ?_, hlt⟩
  by_contra! h0
  have : (round (y * u) : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.mp h0
  linarith [(abs_lt.mp hlt).2]

/-- An integral over all returns is a finite sum, if the integrand vanishes from some point on. -/
theorem setIntegral_hits_eq_sum {f : ℝ → ℝ} {δ y : ℝ} {N : ℕ} (hδ' : δ ≤ 1 / 2) (hy : 0 < y)
    (hf : Integrable f) (hN : ∀ u, (N + 1 - δ) / y ≤ u → f u = 0) :
    ∫ u in hits δ y, f u = ∑ j ∈ Finset.range N, ∫ u in hit δ y j, f u := by
  rw [← integral_biUnion_finset _ (fun j _ => (isOpen_hit δ y j).measurableSet)
    (fun i _ j _ hij => disjoint_hit hδ' hy hij) (fun j _ => hf.integrableOn)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_hits δ y) ?_ ?_
  · rw [hits_eq_iUnion hy]
    exact iUnion₂_subset fun j _ => subset_iUnion _ j
  · rintro u ⟨hu, hu'⟩
    rw [hits_eq_iUnion hy, mem_iUnion] at hu
    obtain ⟨j, hj⟩ := hu
    refine hN u (le_trans ?_ hj.1.le)
    have : N ≤ j := by
      by_contra! hlt
      exact hu' (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hlt, hj⟩)
    have : (N : ℝ) ≤ j := by exact_mod_cast this
    gcongr

theorem setIntegral_hit {f : ℝ → ℝ} {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 0 < y) (j : ℕ) :
    ∫ u in hit δ y j, f u = ∫ u in ((j + 1 - δ) / y)..((j + 1 + δ) / y), f u := by
  rw [intervalIntegral.integral_of_le (by gcongr; linarith), integral_Ioc_eq_integral_Ioo, hit]

theorem tsum_hits_eq {f : ℝ → ℝ} {δ y e : ℝ} {N : ℕ} (hy : 0 < y)
    (hN : ∀ u, (N + 1 - δ) / y ≤ u → f u = 0) (he : |e| ≤ δ) :
    ∑' j : ℕ, f ((j + 1 + e) / y) = ∑ j ∈ Finset.range N, f ((j + 1 + e) / y) := by
  refine tsum_eq_sum fun j hj => hN _ ?_
  have : (N : ℝ) ≤ j := by exact_mod_cast not_lt.mp (mt Finset.mem_range.mpr hj)
  have := (abs_le.mp he).1
  gcongr
  linarith

theorem tsum_hits_add_eq {f : ℝ → ℝ} {δ y : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hy : 0 < y)
    (hN : ∀ u, (N + 1 - δ) / y ≤ u → f u = 0) : EqOn
    (fun e => ∑' j : ℕ, f ((j + 1 + e) / y) + ∑' j : ℕ, f ((j + 1 + -e) / y))
    (fun e => ∑ j ∈ Finset.range N, (f ((j + 1 + e) / y) + f ((j + 1 + -e) / y))) (uIcc 0 δ) := by
  intro e he
  rw [Set.uIcc_of_le hδ] at he
  have h : |e| ≤ δ := abs_le.mpr ⟨by linarith [he.1], he.2⟩
  simp only [tsum_hits_eq hy hN h, tsum_hits_eq hy hN (show |-e| ≤ δ by rwa [abs_neg]),
    Finset.sum_add_distrib]

theorem intervalIntegrable_hits_sum {f : ℝ → ℝ} {δ y : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hy : 0 < y)
    (hf : Continuous f) (hN : ∀ u, (N + 1 - δ) / y ≤ u → f u = 0) : IntervalIntegrable
    (fun e => ∑' j : ℕ, f ((j + 1 + e) / y) + ∑' j : ℕ, f ((j + 1 + -e) / y)) volume 0 δ :=
  ContinuousOn.intervalIntegrable
    ((Continuous.continuousOn (by fun_prop)).congr (tsum_hits_add_eq hδ hy hN))

/-- Equation (4.6): the substitution `u = (j + e) / y`, with the two signs of `e` combined. -/
theorem setIntegral_hits_eq {f : ℝ → ℝ} {δ y : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hy : 0 < y) (hf : Continuous f) (hfi : Integrable f)
    (hN : ∀ u, (N + 1 - δ) / y ≤ u → f u = 0) :
    ∫ u in hits δ y, f u = 1 / y * ∫ e in (0 : ℝ)..δ,
      (∑' j : ℕ, f ((j + 1 + e) / y) + ∑' j : ℕ, f ((j + 1 + -e) / y)) := by
  have h2 := intervalIntegral.integral_congr (μ := volume) (tsum_hits_add_eq hδ hy hN)
  rw [setIntegral_hits_eq_sum hδ' hy hfi hN, h2, intervalIntegral.integral_finsetSum
    (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [setIntegral_hit hδ hy]
  have h3 : ∫ u in ((j + 1 - δ) / y)..((j + 1 + δ) / y), f u =
      1 / y * ∫ e in (-δ)..δ, f ((j + 1 + e) / y) := by
    have := intervalIntegral.integral_comp_add_div (a := -δ) (b := δ) f hy.ne' ((j + 1) / y)
    simp only [← add_div, smul_eq_mul] at this
    rw [this, sub_eq_add_neg]
    field_simp
  have hc : Continuous fun e => f ((j + 1 + e) / y) := by fun_prop
  have h4 : ∫ e in (-δ)..0, f ((j + 1 + e) / y) = ∫ e in (0 : ℝ)..δ, f ((j + 1 + -e) / y) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := δ) fun e => f ((j + 1 + e) / y)
    rw [this, neg_zero]
  rw [h3, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
    (hc.intervalIntegrable _ _), h4, intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), add_comm]

/-! ### The two weights -/

theorem phi_nonneg (u : ℝ) : 0 ≤ phi u := by
  unfold phi
  split_ifs with h
  · have := sub_nonneg.mpr h.2
    positivity
  · exact le_rfl

theorem psi_nonneg (u : ℝ) : 0 ≤ psi u := by
  unfold psi
  split_ifs with h
  · have := h.1
    positivity
  · exact le_rfl

theorem phi_of_nonpos {u : ℝ} (h : u ≤ 0) : phi u = 0 := by
  unfold phi
  split_ifs with h'
  · rw [le_antisymm h h'.1]; norm_num
  · rfl

theorem phi_eq_clamp (u : ℝ) :
    phi u = 60 * (max 0 (min u 1)) ^ 2 * (1 - max 0 (min u 1)) ^ 3 := by
  rcases le_total u 0 with h | h
  · rw [phi_of_nonpos h, min_eq_left (by linarith), max_eq_left h]; norm_num
  rcases le_total u 1 with h' | h'
  · rw [phi_eq h h', min_eq_left h', max_eq_right h]
  · rw [phi_of_one_le h', min_eq_right h', max_eq_right zero_le_one]; norm_num

theorem continuous_phi : Continuous phi := by
  rw [funext phi_eq_clamp]
  fun_prop

theorem sq_mul_psi_eq_clamp (u : ℝ) :
    u ^ 2 * psi u = (max 0 (min u 1)) ^ 2 * ((1 - max 0 (min u 1)) ^ 4 *
      (1 + 8 * max 0 (min u 1))) := by
  rcases lt_or_ge u 0 with h | h
  · rw [psi, ite_eq_right (fun h' => absurd h'.1 (not_le.mpr h)), min_eq_left (by linarith),
      max_eq_left h.le]
    norm_num
  rcases le_total u 1 with h' | h'
  · rw [psi_eq h h', min_eq_left h', max_eq_right h]
  · rw [psi_of_one_le h', min_eq_right h', max_eq_right zero_le_one]; norm_num

theorem continuous_sq_mul_psi : Continuous fun u => u ^ 2 * psi u := by
  rw [funext sq_mul_psi_eq_clamp]
  fun_prop

theorem integrable_phi : Integrable phi := by
  refine continuous_phi.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun u hu => ?_)
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  exact hu.elim (fun h => phi_of_nonpos h.le) fun h => phi_of_one_le h.le

end Paper3
