module

public import Gain55.ChargeSums
public import Gain55.Kernels

@[expose] public section

/-!
The tests (4) summed over a subset S of primary speeds, and the symmetric inequality (5).
The transported errors stay explicit. The diagonal entries of every row kernel vanish.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n α β ε r x y : ℝ} {F B E : ℝ → ℝ} {V S A W : Finset ℕ} {v w p : ℕ}

/-! ### Algebra of double sums -/

theorem kernelSum_congr {K K' : ℝ → ℝ → ℝ}
    (h : ∀ v ∈ A, ∀ w ∈ W, K (pairingX n v w) (pairingY n v w) =
      K' (pairingX n v w) (pairingY n v w)) : kernelSum n K A W = kernelSum n K' A W := by
  unfold kernelSum
  rw [sum_congr rfl fun v hv => sum_congr rfl fun w hw => h v hv w hw]

theorem kernelSum_mono {K K' : ℝ → ℝ → ℝ}
    (h : ∀ v ∈ A, ∀ w ∈ W, K (pairingX n v w) (pairingY n v w) ≤
      K' (pairingX n v w) (pairingY n v w)) : kernelSum n K A W ≤ kernelSum n K' A W :=
  div_le_div_of_nonneg_right (sum_le_sum fun v hv => sum_le_sum fun w hw => h v hv w hw)
    (sq_nonneg n)

theorem kernelSum_add (n : ℝ) (K K' : ℝ → ℝ → ℝ) (A W : Finset ℕ) :
    kernelSum n (fun x y => K x y + K' x y) A W = kernelSum n K A W + kernelSum n K' A W := by
  simp only [kernelSum, sum_add_distrib, add_div]

/-- Split the primary speeds. -/
theorem kernelSum_union_left (n : ℝ) (K : ℝ → ℝ → ℝ) (h : Disjoint A W) (S : Finset ℕ) :
    kernelSum n K (A ∪ W) S = kernelSum n K A S + kernelSum n K W S := by
  unfold kernelSum
  rw [sum_union h, add_div]

/-- Split the partners. -/
theorem kernelSum_union_right (n : ℝ) (K : ℝ → ℝ → ℝ) (S : Finset ℕ) (h : Disjoint A W) :
    kernelSum n K S (A ∪ W) = kernelSum n K S A + kernelSum n K S W := by
  unfold kernelSum
  rw [← add_div, ← sum_add_distrib]
  exact congrArg (· / n^2) (sum_congr rfl fun v _ => sum_union h)

/-- Split both. -/
theorem kernelSum_union (n : ℝ) (K : ℝ → ℝ → ℝ) (h : Disjoint A W) :
    kernelSum n K (A ∪ W) (A ∪ W) = kernelSum n K A A + kernelSum n K A W +
      kernelSum n K W A + kernelSum n K W W := by
  rw [kernelSum_union_left n K h, kernelSum_union_right n K _ h, kernelSum_union_right n K _ h]
  ring

/-- Exchange primary and partner. -/
theorem kernelSum_swap (n : ℝ) (K : ℝ → ℝ → ℝ) (A W : Finset ℕ) :
    kernelSum n K A W = kernelSum n (fun x y => K y x) W A := by
  unfold kernelSum
  rw [sum_comm]
  refine congrArg (· / n^2) (sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_)
  rw [(pairing_swap n w v).1, (pairing_swap n w v).2]

/-- The two orientations across a pair of sets. -/
theorem kernelSum_cross (n : ℝ) (K K' : ℝ → ℝ → ℝ) (A W : Finset ℕ) :
    kernelSum n K A W + kernelSum n K' W A = kernelSum n (fun x y => K x y + K' y x) A W := by
  rw [kernelSum_swap n K' W A, ← kernelSum_add]

/-- Averaging the two orientations does not change a double sum over A × A. -/
theorem kernelSum_symm (n : ℝ) (K : ℝ → ℝ → ℝ) (A : Finset ℕ) :
    kernelSum n K A A = kernelSum n (fun x y => (K x y + K y x)/2) A A := by
  have h := kernelSum_cross n K K A A
  have h' : kernelSum n (fun x y => (K x y + K y x)/2) A A =
      kernelSum n (fun x y => K x y + K y x) A A / 2 := by
    simp only [kernelSum, ← sum_div]; ring
  rw [h', ← h]; ring

/-- A pointwise bound on positive coordinates bounds the double sum by a product of masses. -/
theorem kernelSum_le_mass {K : ℝ → ℝ → ℝ} {c : ℝ} (hn : 0 < n) (hA : posSpeeds A)
    (hW : posSpeeds W) (h : ∀ x y, 0 < x → 0 < y → K x y ≤ c) :
    kernelSum n K A W ≤ c * fracN n A * fracN n W := by
  unfold kernelSum fracN
  have : ∑ v ∈ A, ∑ w ∈ W, K (pairingX n v w) (pairingY n v w) ≤ ∑ _v ∈ A, ∑ _w ∈ W, c :=
    sum_le_sum fun v hv => sum_le_sum fun w hw =>
      h _ _ (pairing_xy_pos hn (hA v hv) (hW w hw)).1 (pairing_xy_pos hn (hA v hv) (hW w hw)).2
  refine (div_le_div_of_nonneg_right this (sq_nonneg n)).trans_eq ?_
  simp only [sum_const, nsmul_eq_mul]
  field_simp

/-! ### The diagonal -/

theorem pairing_diag_xy (n : ℝ) (v : ℕ) (hv : 0 < v) :
    pairingX n v v = 1/n ∧ pairingY n v v = 1/n := by
  have : (0:ℝ) < v := by exact_mod_cast hv
  unfold pairingX pairingY
  rw [Nat.gcd_self]
  constructor <;> field_simp

private theorem charge_diag_pos (hn : 2 ≤ n) (v : ℕ) :
    pairingX n v v = pairingY n v v ∧
      (pairingX n v v = 0 ∨ 0 < pairingX n v v ∧ 3*pairingX n v v + pairingY n v v ≤ 2) := by
  refine ⟨rfl, ?_⟩
  rcases Nat.eq_zero_or_pos v with rfl|hv
  · left; simp [pairingX]
  · right
    obtain ⟨hx,hy⟩ := pairing_diag_xy n v hv
    rw [hx, hy]
    have hn' : 0 < n := by linarith
    refine ⟨by positivity, ?_⟩
    have : 1/n ≤ 1/2 := one_div_le_one_div_of_le two_pos hn
    linarith

/-- The kernels vanish for 3x + y ≤ 2, when no positive index can contribute. -/
theorem pairingR_small (hF : PairingProfile F α) (hx : 0 < x) (h : 3*x+y ≤ 2) :
    pairingR F α r x y = 0 := by
  rw [pairingR_eq_sum (M := 0) hF hx (by simpa using h), range_zero, sum_empty, zero_div]

theorem pairingRPlus_small (hF : PairingProfile F α) (hx : 0 < x) (h : 3*x+y ≤ 2) :
    pairingRPlus F x y = 0 := by
  rw [pairingRPlus_eq_sum (M := 0) hF hx (by simpa using h), range_zero, sum_empty, zero_div]

/-- The diagonal entries of R vanish. -/
theorem pairingR_diag (hF : PairingProfile F α) (hn : 2 ≤ n) (r : ℝ) (v : ℕ) :
    pairingR F α r (pairingX n v v) (pairingY n v v) = 0 := by
  rcases (charge_diag_pos hn v).2 with h|⟨h,h'⟩
  · rw [pairingR, h, zero_mul, div_zero]
  · exact pairingR_small hF h h'

/-- The diagonal entries of R⁺ vanish. -/
theorem pairingRPlus_diag (hF : PairingProfile F α) (hn : 2 ≤ n) (v : ℕ) :
    pairingRPlus F (pairingX n v v) (pairingY n v v) = 0 := by
  rcases (charge_diag_pos hn v).2 with h|⟨h,h'⟩
  · rw [pairingRPlus, h, zero_mul, div_zero]
  · exact pairingRPlus_small hF h h'

theorem rowSlower_diag (hF : PairingProfile F 1) (hn : 2 ≤ n) (v : ℕ) :
    rowSlower F (pairingX n v v) (pairingY n v v) = 0 := by
  rw [rowSlower, ite_eq_left (charge_diag_pos hn v).1.le, pairingR_diag hF hn]

theorem kernelK_diag (hF : PairingProfile F 1) (hn : 2 ≤ n) (r : ℝ) (v : ℕ) :
    kernelK F r (pairingX n v v) (pairingY n v v) = 0 := by
  have h := pairingR_diag hF hn r v
  rw [← (charge_diag_pos hn v).1] at h ⊢
  rw [kernelK, h]; norm_num

theorem kernelKPlus_diag (hF : PairingProfile F 1) (hn : 2 ≤ n) (v : ℕ) :
    kernelKPlus F (pairingX n v v) (pairingY n v v) = 0 := by
  have h := pairingR_diag hF hn 1 v
  have h' := pairingRPlus_diag hF hn v
  rw [← (charge_diag_pos hn v).1] at h h' ⊢
  rw [kernelKPlus, ite_eq_left le_rfl, h, h']; norm_num

theorem jointRo_diag (hB : PairingProfile B β) (hE : PairingProfile E ε) (hn : 2 ≤ n)
    (r : ℝ) (v : ℕ) : jointRo B E β ε r (pairingX n v v) (pairingY n v v) = 0 := by
  rw [jointRo, pairingR_diag hB hn, pairingR_diag hE hn, add_zero]

/-! ### Symmetrization -/

private theorem charge_xy_order (hn : 0 < n) (hv : 0 < v) :
    (pairingX n v w < pairingY n v w ↔ w < v) ∧ (pairingX n v w = pairingY n v w ↔ w = v) := by
  have hg : (0:ℝ) < v.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_left w hv
  unfold pairingX pairingY
  constructor
  · rw [div_lt_div_iff_of_pos_right (by positivity), Nat.cast_lt]
  · rw [div_left_inj₀ (by positivity), Nat.cast_inj]

/-- Grouping reverse orientations turns R into K. -/
theorem kernelSum_kernelK (n : ℝ) (F : ℝ → ℝ) (r : ℝ) (A : Finset ℕ) :
    kernelSum n (pairingR F 1 r) A A = kernelSum n (kernelK F r) A A :=
  kernelSum_symm n _ A

/-- Grouping reverse orientations turns the rows of the second test into K⁺. -/
theorem kernelSum_kernelKPlus (hF : PairingProfile F 1) (hn : 2 ≤ n) (A : Finset ℕ) :
    kernelSum n (rowSlower F) A A = kernelSum n (kernelKPlus F) A A := by
  rw [kernelSum_symm]
  refine kernelSum_congr fun v _ w _ => ?_
  by_cases hvw : v = w
  · subst hvw
    have h := rowSlower_diag hF hn v
    rw [kernelKPlus_diag hF hn]
    rw [← (charge_diag_pos hn v).1] at h ⊢
    rw [h]; norm_num
  have hxy : pairingX n v w ≠ pairingY n v w := by
    have hg : (0:ℝ) < v.gcd w := by
      exact_mod_cast Nat.pos_of_ne_zero fun h => hvw (by
        rw [(Nat.gcd_eq_zero_iff.mp h).1, (Nat.gcd_eq_zero_iff.mp h).2])
    have hn' : 0 < n := by linarith
    unfold pairingX pairingY
    rw [Ne, div_left_inj₀ (by positivity), Nat.cast_inj]
    exact fun h => hvw h.symm
  rcases lt_or_gt_of_ne hxy with h|h
  · simp only [rowSlower, kernelKPlus, ite_eq_left h.le, ite_eq_right (not_le.mpr h)]
  · simp only [rowSlower, kernelKPlus, ite_eq_left h.le, ite_eq_right (not_le.mpr h)]
    ring

/-! ### The summed tests -/

private theorem charge_sum_erase (n : ℝ) (K : ℝ → ℝ → ℝ) (hS : S ⊆ V)
    (h : ∀ v, K (pairingX n v v) (pairingY n v v) = 0) :
    ∑ v ∈ S, (∑ w ∈ V.erase v, K (pairingX n v w) (pairingY n v w))/n^2 = kernelSum n K S V := by
  unfold kernelSum
  rw [sum_div]
  refine sum_congr rfl fun v hv => ?_
  rw [← sum_erase_add _ _ (hS hv), h v, add_zero]

private theorem charge_mass (S : Finset ℕ) : ∑ _v ∈ S, α/n = α * fracN n S := by
  rw [sum_const, nsmul_eq_mul, fracN]; ring

/-- The first test of (4) with r = 1, summed over S, for a profile of mass α. -/
theorem Almost.test_paid_mass (H : Almost n V) (hS : S ⊆ V) (hF : PairingProfile F α) :
    α * fracN n S ≤ α * charge n V S + kernelSum n (pairingR F α 1) S V +
      ∑ v ∈ S, (pairingError n V v (pairingInv F α) α 1 1 (pairingPaid n V v) +
        pairingError n V v (pairingInv F α) α 1 (-1) (pairingPaid n V v))/2 := by
  have h := sum_le_sum fun v hv => H.pairing_row_bound (hS hv) hF
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← charge_eq, charge_mass,
    charge_sum_erase n _ hS (pairingR_diag hF (by linarith [H.large]) 1)] at h
  exact h

/-- The first test of (4) with r = 2, summed over S, for a profile of mass α. -/
theorem Almost.test_later_mass (H : Almost n V) (hS : S ⊆ V) (hF : PairingProfile F α) :
    α * fracN n S ≤ α * min (charge n V S) (0.055 + holes n V) +
      kernelSum n (pairingR F α 2) S V +
      ∑ v ∈ S, pairingError n V v (pairingInv F α) α 2 1 (pairingPaidLater n V v) := by
  have h := sum_le_sum fun v hv =>
    interval_pairing_later (by linarith [H.large] : 2 < n) H.pos (hS hv) hF hF.inverse
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, charge_mass,
    charge_sum_erase n _ hS (pairingR_diag hF (by linarith [H.large]) 2)] at h
  linarith [mul_le_mul_of_nonneg_left (H.charge_later_le hS) hF.pos.le]

/-- The first test of (4) with r = 1, summed over S. -/
theorem Almost.test_paid (H : Almost n V) (hS : S ⊆ V) (hF : PairingProfile F 1) :
    fracN n S ≤ charge n V S + kernelSum n (pairingR F 1 1) S V +
      ∑ v ∈ S, (pairingError n V v (pairingInv F 1) 1 1 1 (pairingPaid n V v) +
        pairingError n V v (pairingInv F 1) 1 1 (-1) (pairingPaid n V v))/2 := by
  simpa only [one_mul] using H.test_paid_mass hS hF

/-- The first test of (4) with r = 2, summed over S. -/
theorem Almost.test_later (H : Almost n V) (hS : S ⊆ V) (hF : PairingProfile F 1) :
    fracN n S ≤ min (charge n V S) (0.055 + holes n V) + kernelSum n (pairingR F 1 2) S V +
      ∑ v ∈ S, pairingError n V v (pairingInv F 1) 1 2 1 (pairingPaidLater n V v) := by
  simpa only [one_mul] using H.test_later_mass hS hF

/-- The second test of (4), summed over S. -/
theorem Almost.test_slower (H : Almost n V) (hS : S ⊆ V) (hF : PairingProfile F 1) :
    fracN n S ≤ min (charge n V S) (0.055 + holes n V) + kernelSum n (rowSlower F) S V +
      ∑ v ∈ S, (pairingError n V v (pairingInv F 1) 1 1 1 (pairingPaidSlower n V v) +
        pairingError n V v (pairingInv F 1) 1 1 (-1) (pairingPaidSlower n V v))/2 := by
  have hn : 0 < n := H.nz
  have hrow (v) (hv : v ∈ V) : ∑ w ∈ V.filter (· < v),
        pairingR F 1 1 (pairingX n v w) (pairingY n v w) +
      ∑ w ∈ V.filter (v < ·), pairingRPlus F (pairingX n v w) (pairingY n v w) =
      ∑ w ∈ V.erase v, rowSlower F (pairingX n v w) (pairingY n v w) := by
    have e₁ : V.filter (· < v) = (V.erase v).filter (· < v) := by
      ext w; simp only [mem_filter, mem_erase]; grind
    have e₂ : V.filter (v < ·) = (V.erase v).filter (fun w => ¬ w < v) := by
      ext w; simp only [mem_filter, mem_erase]; grind
    rw [e₁, e₂, ← sum_ite]
    refine sum_congr rfl fun w hw => ?_
    have h := charge_xy_order (w := w) hn (H.pos v hv)
    by_cases hwv : w < v
    · rw [ite_eq_left hwv, rowSlower, ite_eq_left (h.1.mpr hwv).le]
    · rw [ite_eq_right hwv, rowSlower, ite_eq_right]
      rw [le_iff_lt_or_eq, h.1, h.2]
      exact fun h' => h'.elim hwv (ne_of_mem_erase hw)
  have h := sum_le_sum fun v hv => by
    have h := interval_pairing_slower (by linarith [H.large] : 2 < n) H.pos (hS hv) hF hF.inverse
    rwa [hrow v (hS hv), one_mul] at h
  rw [sum_add_distrib, sum_add_distrib, charge_mass, one_mul,
    charge_sum_erase n _ hS (rowSlower_diag hF (by linarith [H.large]))] at h
  linarith [H.charge_slower_le hS]

/-- (5) with the exact error. The summed left side is μ and the charge is η + δ. -/
theorem Almost.symmetric_bound (H : Almost n V) (hF : PairingProfile F 1) :
    1 ≤ kernelSum n (kernelKPlus F) V V + holes n V +
      ∑ v ∈ V, (pairingError n V v (pairingInv F 1) 1 1 1 (pairingPaidSlower n V v) +
        pairingError n V v (pairingInv F 1) 1 1 (-1) (pairingPaidSlower n V v))/2 := by
  have h := H.test_slower (Subset.refl V) hF
  rw [H.mass, kernelSum_kernelKPlus hF (by linarith [H.large])] at h
  linarith [min_le_right (charge n V V) (0.055 + holes n V)]

/-- (5) as in the paper, from any bound e on the transported error with e + δ ≤ Δ. -/
theorem Almost.symmetric_allowance (H : Almost n V) (hF : PairingProfile F 1) {e : ℝ}
    (herr : ∑ v ∈ V, (pairingError n V v (pairingInv F 1) 1 1 1 (pairingPaidSlower n V v) +
      pairingError n V v (pairingInv F 1) 1 1 (-1) (pairingPaidSlower n V v))/2 ≤ e)
    (he : e + 0.00000000000001 ≤ pairingAllowance) :
    1 - pairingAllowance ≤ kernelSum n (kernelKPlus F) V V := by
  linarith [H.symmetric_bound hF, H.loss]

end LonelyRunner.Gain55
