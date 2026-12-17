module

public import Gain55.HighGraphMixed
public import Gain55.TableTests
public import Gain55.SelectedBounds

@[expose] public section

/-!
The graph on the high integers: the edge bounds (25), the edge inequality from the first test of
(4) on the high rows, and the selection with (26), (29) and (30) in the form used in Section 7.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n ℓ₀ : ℝ} {V S A W : Finset ℕ} {G Y Ps u u' : ℕ} {F : ℝ → ℝ}

/-! ### The edge weight (25) -/

theorem highEdge_comm (F : ℝ → ℝ) (n : ℝ) (u u' : ℕ) : highEdge F n u u' = highEdge F n u' u := by
  unfold highEdge
  rw [(pairing_swap n u u').1, (pairing_swap n u u').2, kernelK_symm]

theorem highEdge_nonneg (F : ℝ → ℝ) (n : ℝ) (u u' : ℕ) : 0 ≤ highEdge F n u u' :=
  div_nonneg (le_max_left _ _) (by norm_num)

/-- f vanishes on the diagonal. -/
theorem highEdge_diag (hn : 2 ≤ n) (u : ℕ) : highEdge mainF n u u = 0 := by
  rw [highEdge, kernelK_diag highGraph_profile hn]
  norm_num

/-- Every bound on K for 0 < x ≤ y bounds f for u' ≤ u. -/
private theorem highEdge_le {k : ℝ} (hk : 0.627 ≤ k)
    (h : kernelK F 1 (pairingX n u u') (pairingY n u u') ≤ k) :
    highEdge F n u u' ≤ (k-0.627)/0.3734 :=
  div_le_div_of_nonneg_right (max_le (by linarith) (by linarith)) (by norm_num)

private theorem highGraph_xy (hn : 0 < n) (hu : 0 < u) (hu' : 0 < u') (h : u' ≤ u) :
    0 < pairingX n u u' ∧ pairingX n u u' ≤ pairingY n u u' := by
  refine ⟨(pairing_xy_pos hn hu hu').1, ?_⟩
  unfold pairingX pairingY
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- 0 ≤ f ≤ 1 on positive integers. -/
theorem highEdge_mem (hM : MainBounds mainF) (hn : 0 < n) (hu : 0 < u) (hu' : 0 < u') :
    highEdge mainF n u u' ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨highEdge_nonneg _ _ _ _, ?_⟩
  wlog h : u' ≤ u generalizing u u'
  · rw [highEdge_comm]
    exact this hu' hu (by omega)
  obtain ⟨hx, hxy⟩ := highGraph_xy hn hu hu' h
  exact (highEdge_le (by norm_num) (hM.kernel _ _ hx hxy)).trans_eq (by norm_num)

/-- (25). An edge of positive weight between high integers has g ≥ 2 and y_* < 4, and its weight is
at most 0.273/κ for y_* ≥ 1.9. -/
theorem highEdge_pos (hM : MainBounds mainF) (hn : 0 < n) (hu : 4*n/3 < (u:ℝ))
    (hu' : 4*n/3 < (u':ℝ)) (hf : 0 < highEdge mainF n u u') :
    2 ≤ u.gcd u' ∧ max (u:ℝ) u' < 4*n*u.gcd u' ∧
      (1.9*n*u.gcd u' ≤ max (u:ℝ) u' → highEdge mainF n u u' ≤ 0.273/0.3734) := by
  wlog h : u' ≤ u generalizing u u'
  · have h' := this hu' hu (by rwa [highEdge_comm]) (by omega)
    rwa [Nat.gcd_comm, max_comm, highEdge_comm] at h'
  have p (v : ℕ) (hv : 4*n/3 < (v:ℝ)) : 0 < v := by
    have : (0:ℝ) < v := lt_trans (by positivity) hv
    exact_mod_cast this
  have hg0 := Nat.gcd_pos_of_pos_left u' (p u hu)
  have hg : (0:ℝ) < u.gcd u' := by exact_mod_cast hg0
  obtain ⟨hx, hxy⟩ := highGraph_xy hn (p u hu) (p u' hu') h
  have hfar : ¬ (4/3 ≤ pairingX n u u' ∨ 4 ≤ pairingY n u u') := by
    intro h'
    have := highEdge_le (n := n) (u := u) (u' := u') le_rfl (hM.far _ _ hx hxy h')
    rw [sub_self, zero_div] at this
    linarith
  push Not at hfar
  have hm : max (u:ℝ) u' = u := max_eq_left (by exact_mod_cast h)
  rw [hm]
  refine ⟨?_, ?_, fun h' => ?_⟩
  · by_contra! h2
    have h1 : u.gcd u' = 1 := by omega
    have := hfar.1
    rw [pairingX, h1, Nat.cast_one, mul_one, div_lt_iff₀ hn] at this
    linarith
  · have := hfar.2
    rw [pairingY, div_lt_iff₀ (by positivity)] at this
    linarith
  · have hy : 1.9 ≤ pairingY n u u' := by
      rw [pairingY, le_div_iff₀ (by positivity)]
      linarith
    exact (highEdge_le (by norm_num) (hM.middle _ _ hx hxy hy)).trans_eq (by norm_num)

/-! ### The regular speeds as multiples of their quotients -/

private theorem highGraph_inj (hG : 0 < G) (A : Finset ℕ) :
    Set.InjOn (fun u => G*u) (↑A : Set ℕ) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hG h

/-- Dividing both speeds by G does not change a double sum. -/
theorem highGraph_sum_scale (hG : 0 < G) (n : ℝ) (K : ℝ → ℝ → ℝ) (A W : Finset ℕ) :
    kernelSum n K (A.image (G * ·)) (W.image (G * ·)) = kernelSum n K A W := by
  unfold kernelSum
  rw [sum_image (highGraph_inj hG A)]
  refine congrArg (· / n^2) (sum_congr rfl fun u _ => ?_)
  rw [sum_image (highGraph_inj hG W)]
  refine sum_congr rfl fun w _ => ?_
  rw [(pairing_scale hG u w).1, (pairing_scale hG u w).2]

theorem highGraph_mass_scale (hG : 0 < G) (n : ℝ) (A : Finset ℕ) :
    fracN n (A.image (G * ·)) = fracN n A := by
  rw [fracN, card_image_of_injOn (highGraph_inj hG A), fracN]

theorem highGraph_mult (V : Finset ℕ) (G : ℕ) :
    mult G V = (regularQuotients V G).image (G * ·) := by
  ext v
  simp only [regularQuotients, image_image, mem_image, Function.comp]
  constructor
  · exact fun hv => ⟨v, hv, Nat.mul_div_cancel' (mem_filter.mp hv).2⟩
  · rintro ⟨w, hw, rfl⟩
    rwa [Nat.mul_div_cancel' (mem_filter.mp hw).2]

/-- The charge of the high regular speeds is at most C₀ - C_L. -/
theorem Core.highGraph_charge (HG : Core n V G) :
    charge n V ((highQuotients n V G).image (G * ·)) ≤ coreCost n V G - lowCost n V G := by
  obtain ⟨hd, hu⟩ := quotient_split n V G
  have h := HG.cost
  rw [highGraph_mult, ← hu, charge_eq, sum_image (highGraph_inj HG.pos _), sum_union hd] at h
  rw [charge_eq, sum_image (highGraph_inj HG.pos _)]
  unfold coreCost excMass lowCost
  linarith

/-- The partners of the high rows: high, low and exceptional speeds. -/
theorem highGraph_partners (HG : Core n V G) (K : ℝ → ℝ → ℝ) (S : Finset ℕ) :
    kernelSum n K S V = kernelSum n K S ((highQuotients n V G).image (G * ·)) +
      kernelSum n K S ((lowQuotients n V G).image (G * ·)) + kernelSum n K S (exc G V) := by
  obtain ⟨hd, hu⟩ := quotient_split n V G
  have hV : V = mult G V ∪ exc G V := (filter_union_filter_not_eq _ V).symm
  have hd' : Disjoint (mult G V) (exc G V) := disjoint_filter_filter_not _ _ _
  conv_lhs => rw [hV]
  rw [kernelSum_union_right n K S hd', highGraph_mult, ← hu, image_union,
    kernelSum_union_right n K S ((disjoint_image fun _ _ h =>
      Nat.eq_of_mul_eq_mul_left HG.pos h).mpr hd)]

/-! ### The edge inequality -/

/-- The slopes of the main profile are at most 9. -/
theorem highGraph_lipschitz (s t : ℝ) : |mainF s - mainF t| ≤ 9*|s-t| := by
  have hs : TableSteep mainTable 1 1 := by decide +kernel
  have h := tableProfile_steep mainTable_valid one_pos hs s t
  rw [Nat.cast_one, mul_one, div_one] at h
  exact h

/-- The internal pairs cost at most 0.627(h² - h/N) plus κ times the edge sum. -/
private theorem highGraph_internal (hn : 2 ≤ n) (A : Finset ℕ) :
    kernelSum n (pairingR mainF 1 1) A A ≤ 0.627*(fracN n A^2 - fracN n A/n) +
      0.3734*selEdge n (fun _ => 1) (highEdge mainF n) A := by
  have hn0 : 0 < n := by linarith
  rw [kernelSum_kernelK]
  have h : ∑ v ∈ A, ∑ w ∈ A, kernelK mainF 1 (pairingX n v w) (pairingY n v w) ≤
      ∑ v ∈ A, ∑ w ∈ A, (0.627 - (if v = w then 0.627 else 0) +
        0.3734*highEdge mainF n v w) := by
    refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
    by_cases hvw : v = w
    · subst hvw
      rw [kernelK_diag highGraph_profile hn, highEdge_diag hn, ite_eq_left rfl]
      norm_num
    · rw [ite_eq_right hvw, highEdge, mul_div_cancel₀ _ (by norm_num : (0.3734:ℝ) ≠ 0)]
      linarith [le_max_right 0 (kernelK mainF 1 (pairingX n v w) (pairingY n v w) - 0.627)]
  have e : ∑ v ∈ A, ∑ w ∈ A, (0.627 - (if v = w then (0.627:ℝ) else 0) +
      0.3734*highEdge mainF n v w) = (A.card:ℝ)*((A.card:ℝ)*0.627) - (A.card:ℝ)*0.627 +
        0.3734*∑ v ∈ A, ∑ w ∈ A, highEdge mainF n v w := by
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_ite_eq]
    congr 2
    rw [sum_congr rfl fun v hv => ite_eq_left hv, sum_const, nsmul_eq_mul]
  rw [e] at h
  refine (div_le_div_of_nonneg_right h (sq_nonneg n)).trans_eq ?_
  simp only [selEdge, one_mul, fracN]
  field_simp

/-- The unit-weight edge inequality before (26), for each column (r₀, e). The bound h ≥ 0.08 lets
the diagonal saving 0.627h/N absorb 0.05/N. -/
theorem Almost.highGraph_edge (H : Almost n V) (HG : Core n V G) (hM : MainBounds mainF) {A : ℝ → ℝ}
    (hL : LatticeBounds mainF A) (hPs : 11 ≤ Ps) (hY : 64 ≤ Y) (h0 : 0 ≤ ℓ₀)
    (hl : ℓ₀ ≤ lowMass n V G) (hh : 0.08 ≤ highMass n V G) {c : ℝ × ℝ} (hc : c ∈ mixedColumns) :
    highMass n V G^2 - graphLoss (J n V) (lowMass n V G) (excMass n V G) c.1 c.2 ≤
      selEdge n (fun _ => 1) (highEdge mainF n) (highQuotients n V G) -
        selPenalty n (fun _ => 1) (highPenalty n V G Y Ps ℓ₀) (highQuotients n V G) := by
  have hn := H.nz
  have hn2 : 2 ≤ n := by linarith [H.large]
  set U := highQuotients n V G with hU
  have hSV : U.image (G * ·) ⊆ V := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    exact (H.quotient_pos (mem_filter.mp hu).1).2
  have htest := H.test_paid hSV highGraph_profile
  have herr := H.pairing_error_paid (L := 9) (Λ := 9) hSV highGraph_profile
    highGraph_lipschitz le_rfl
  rw [highGraph_partners HG, highGraph_sum_scale HG.pos, highGraph_sum_scale HG.pos,
    highGraph_mass_scale HG.pos] at htest
  have hcharge := HG.highGraph_charge
  have hint := highGraph_internal hn2 U
  have hexc := kernelSum_le_mass (n := n) (K := pairingR mainF 1 1) (c := 1.475)
    (A := U.image (G * ·)) (W := exc G V) hn (fun v hv => H.pos v (hSV hv))
    (fun v hv => H.pos v (mem_filter.mp hv).1) fun x y hx hy => by
      rcases le_total x y with h|h
      · linarith [hM.row x y hx h]
      · exact hM.reverse y x hy h
  rw [highGraph_mass_scale HG.pos] at hexc
  have hmix := H.highGraph_mixed (Ps := Ps) (Y := Y) hM hL hPs hY h0 hl hc
  change kernelSum n (pairingR mainF 1 1) U (lowQuotients n V G) ≤ _ at hmix
  have hCL := H.highGraph_cost_nonneg G
  have hsum := H.high_low G
  have hl0 : 0 ≤ lowMass n V G := h0.trans hl
  have hz0 : 0 ≤ excMass n V G := div_nonneg (Nat.cast_nonneg _) hn.le
  have hpen : 0.3734/n * ∑ u ∈ U, highPenalty n V G Y Ps ℓ₀ u =
      0.3734*selPenalty n (fun _ => 1) (highPenalty n V G Y Ps ℓ₀) U := by
    simp only [selPenalty, one_mul]; ring
  have hdiag : 0 ≤ (0.627*highMass n V G - 0.05)/n := div_nonneg (by linarith) hn.le
  rw [hpen] at hmix
  have hloss : graphLoss (J n V) (lowMass n V G) (excMass n V G) c.1 c.2 =
      (highMass n V G*(0.055422+0.4746*excMass n V G) + coreCost n V G + 0.000005 -
        ((1.0004-c.1)*highMass n V G*lowMass n V G - c.2))/0.3734 := by
    rw [graphLoss, coreCost, show 1.055 - excMass n V G - lowMass n V G = highMass n V G by
      linarith]
  have hmass : fracN n U = highMass n V G := rfl
  have hz : fracN n (exc G V) = excMass n V G := rfl
  rw [hmass] at htest hint hexc
  rw [hz] at hexc
  rw [hloss]
  set h := highMass n V G
  set ℓ := lowMass n V G
  set z := excMass n V G
  set E := selEdge n (fun _ => 1) (highEdge mainF n) U
  set P := selPenalty n (fun _ => 1) (highPenalty n V G Y Ps ℓ₀) U
  have hhμ : h*(h+ℓ+z) = h*1.055 := by rw [show h+ℓ+z = 1.055 by linarith]
  have hCL' : 0 ≤ lowCost n V G*(1-0.4*0.3734*h) :=
    mul_nonneg hCL (by linarith)
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by norm_num)]
  have e1 : (0.627*h-0.05)/n = 0.627*(h/n) - 0.05/n := by ring
  rw [e1] at hdiag
  linarith

/-! ### The selection -/

/-- The weights w on the high integers and the selected subset S, with everything Section 7 uses.
Here m = h - C₀, D = 𝓓/κ, x₀ = 1.9Y and L_u = log₊(u/N/x₀). -/
structure HighSelection (n : ℝ) (V : Finset ℕ) (G Y Ps : ℕ) (ℓ₀ lam D b₀ : ℝ) (w : ℕ → ℝ)
    (S : Finset ℕ) : Prop where
  subset : S ⊆ highQuotients n V G
  unit : ∀ u ∈ highQuotients n V G, w u ∈ Set.Icc (0:ℝ) 1
  le_weight : ∀ u ∈ highQuotients n V G, w u ≤ weight n V (G*u)
  /-- The full mass is m = h - C₀. -/
  total : selMass n w (highQuotients n V G) = highMass n V G - coreCost n V G
  /-- (26), first inequality. -/
  graph : (highMass n V G - coreCost n V G)^2 - D ≤
    selEdge n w (highEdge mainF n) (highQuotients n V G) -
      selPenalty n w (highPenalty n V G Y Ps ℓ₀) (highQuotients n V G)
  /-- S maximizes the objective. -/
  maximal : ∀ U ⊆ highQuotients n V G,
    selObjective n lam w (highPenalty n V G Y Ps ℓ₀) (highEdge mainF n) U ≤
      selObjective n lam w (highPenalty n V G Y Ps ℓ₀) (highEdge mainF n) S
  /-- (29), the three inequalities, and s > 0. -/
  objective : b₀ ≤ selObjective n lam w (highPenalty n V G Y Ps ℓ₀) (highEdge mainF n) S
  square : b₀ ≤ selMass n w S^2 - lam*selMass n w S
  mass_le : selMass n w S ≤ 0.944999 + J n V - lowMass n V G - 0.126*excMass n V G
  mass_pos : 0 < selMass n w S
  /-- (30), where d₀/(λ + B(x₀)) is the paper's γ. -/
  cost : ∀ d₀ : ℝ, 0 ≤ d₀ → d₀/n * ∑ u ∈ S, w u * Real.posLog (u/n/(1.9*Y)) ≤
    d₀/(lam + selectionProfile ℓ₀ (cutoffRho Y Ps) (1.9*Y))/n^2 * ∑ u ∈ S, ∑ u' ∈ S,
      w u * w u' * highEdge mainF n u u' *
        max (Real.posLog (u/n/(1.9*Y))) (Real.posLog (u'/n/(1.9*Y)))
  /-- The last step of (33), from any count of the selected integers. -/
  count : ∀ (P : Finset ℕ) (t F : ℕ → ℝ) (Z : ℝ), 0 < Z → (∀ p ∈ P, 0 < F p) →
    (∑ u ∈ S, Real.exp (t u)) ≤ n*Z*∏ p ∈ P, F p →
    selMass n (fun u => w u * t u) S ≤ selMass n w S * Real.log (Z / selMass n w S) +
      selMass n w S * ∑ p ∈ P, Real.log (F p)

/-- The selection of Section 7. The hypotheses are the profile bounds (6), the lattice estimates
(20b), h ≥ 0.12 (so m > 0), 0 ≤ ℓ₀ ≤ ℓ, a positive denominator in γ, and (28) for one column. -/
theorem Almost.high_selection (H : Almost n V) (HG : Core n V G) (hM : MainBounds mainF)
    {A : ℝ → ℝ} (hL : LatticeBounds mainF A) (hPs : 11 ≤ Ps) (hY : 64 ≤ Y) (h0 : 0 ≤ ℓ₀)
    (hl : ℓ₀ ≤ lowMass n V G) (hh : 0.12 ≤ highMass n V G) {c : ℝ × ℝ} (hc : c ∈ mixedColumns)
    {lam b₀ : ℝ} (hb : 0 < b₀)
    (hden : 0 < lam + selectionProfile ℓ₀ (cutoffRho Y Ps) (1.9*Y))
    (h28 : b₀ ≤ (highMass n V G - coreCost n V G)^2 -
      graphLoss (J n V) (lowMass n V G) (excMass n V G) c.1 c.2 -
        lam*(highMass n V G - coreCost n V G)) :
    ∃ (w : ℕ → ℝ) (S : Finset ℕ), HighSelection n V G Y Ps ℓ₀ lam
      (graphLoss (J n V) (lowMass n V G) (excMass n V G) c.1 c.2) b₀ w S := by
  have hn := H.nz
  have hm : 0 < highMass n V G - coreCost n V G := by
    have hz : 0 ≤ excMass n V G := div_nonneg (Nat.cast_nonneg _) hn.le
    rw [coreCost]
    linarith [H.J_bounds.1]
  have hupos (u) (hu : u ∈ highQuotients n V G) : 0 < u :=
    (H.quotient_pos (mem_filter.mp hu).1).1
  obtain ⟨w, hmass, hw⟩ := H.high_weights HG hm le_rfl
  change selMass n w _ = highMass n V G - coreCost n V G at hmass
  have hw1 := fun u hu => (hw u hu).1
  have hpen := fun u (_ : u ∈ highQuotients n V G) => highPenalty_nonneg n V G Y Ps ℓ₀ u
  have hunit := H.highGraph_edge HG hM hL hPs hY h0 hl (by linarith) hc
  have e1 : selMass n (fun _ => 1) (highQuotients n V G) = highMass n V G := by
    rw [selMass, sum_const, nsmul_eq_mul, mul_one, ← div_eq_inv_mul]; rfl
  rw [← e1] at hunit
  obtain ⟨h26, S, hS, hmax, hobj, hsq, hle⟩ := graph_selection _ n lam _ b₀ w _ _ hn hw1 hpen
    (fun u hu v hv => (highEdge_mem hM hn (hupos u hu) (hupos v hv)).2) hunit
    (by rw [hmass]; exact h28)
  rw [hmass] at h26 hle
  have hs : 0 < selMass n w S := by
    refine lt_of_le_of_ne (mul_nonneg (inv_pos.mpr hn).le
      (sum_nonneg fun u hu => (hw1 u (hS hu)).1)) fun heq => ?_
    rw [← heq] at hsq
    linarith
  refine ⟨w, S, hS, hw1, fun u hu => (hw u hu).2, hmass, h26, hmax, hobj, hsq, ?_, hs,
    fun d₀ hd => ?_, fun P t F Z hZ hF =>
      log_comparison S P w t F n Z hn hZ hs hF fun u hu => hw1 u (hS hu)⟩
  · refine hle.trans_eq ?_
    rw [coreCost]
    linarith [H.high_low G]
  · have hY' : (0:ℝ) < 1.9*Y := by
      have : (64:ℝ) ≤ Y := by exact_mod_cast hY
      linarith
    exact selection_cost_profile hn hY' h0 hd hden (fun u hu => (hw1 u hu).1) hS hmax

/-- The second inequality of (26) for the selected weights, from any bound a on (14). -/
theorem HighSelection.cap {lam D b₀ : ℝ} {w : ℕ → ℝ}
    (h : HighSelection n V G Y Ps ℓ₀ lam D b₀ w S) (H : Almost n V)
    (HG : Core n V G) {p k : ℕ} (hd : p^k ∣ G) {a : ℝ}
    (ha : fracN n (mult (p^(k+1)) V) - charge n V (mult (p^(k+1)) V) ≤ a) (cutoff : ℕ) :
    selMass n w (mult p S) + (if p ≤ cutoff then lowPrimeMass n V G p else 0) ≤ a :=
  weighted_cap_transfer H.one H.pos HG.pos hd h.subset (fun u hu => h.le_weight u (h.subset hu))
    ha cutoff

end LonelyRunner.Gain55
