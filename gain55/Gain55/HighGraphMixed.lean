module

public import Gain55.HighGraphRow

@[expose] public section

/-!
The saving (24) for the pairs across the cutoff 4N/3. A low partner with R > 0.40 shares with u
either a small prime or one fixed integer above P_*. All other partners save 0.4κ, κ = 0.3734.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n ℓ₀ : ℝ} {V U : Finset ℕ} {G Y Ps u w : ℕ}

/-! ### The penalty -/

theorem highGraph_profile_nonneg (ell ρ x : ℝ) : 0 ≤ selectionProfile ell ρ x :=
  le_max_of_le_left (mul_nonneg (by norm_num) (le_max_left _ _))

/-- Π_u ≥ 0. -/
theorem highPenalty_nonneg (n : ℝ) (V : Finset ℕ) (G Y Ps : ℕ) (ℓ₀ : ℝ) (u : ℕ) :
    0 ≤ highPenalty n V G Y Ps ℓ₀ u := by
  unfold highPenalty selectionDiscount
  split_ifs
  · exact sub_nonneg.mpr (min_le_left _ _)
  · rw [sub_zero]; exact highGraph_profile_nonneg _ _ _

/-- Beyond x₀ = 1.9Y there is no discount. -/
theorem highPenalty_far (h : 1.9*(Y:ℝ) < u/n) : highPenalty n V G Y Ps ℓ₀ u =
    selectionProfile ℓ₀ (cutoffRho Y Ps) (u/n) := by
  rw [highPenalty, selectionDiscount, ite_eq_right (not_le.mpr h), sub_zero]

/-- Low quotients are positive, at most 4n/3, and their multiples by G have weights in [0,1]. -/
theorem Almost.highGraph_low (H : Almost n V) (hw : w ∈ lowQuotients n V G) :
    0 < w ∧ (w:ℝ) ≤ 4*n/3 ∧ 0 ≤ weight n V (G*w) ∧ 0 ≤ row n V (G*w) := by
  obtain ⟨hr, hc⟩ := mem_filter.mp hw
  obtain ⟨h0, hV⟩ := H.quotient_pos hr
  exact ⟨h0, hc, (weight_range H.one V (H.pos _ hV)).1, (row_range H.one V (H.pos _ hV)).1⟩

theorem Almost.highGraph_prime_nonneg (H : Almost n V) (G p : ℕ) : 0 ≤ lowPrimeMass n V G p :=
  mul_nonneg (inv_pos.mpr H.nz).le
    (sum_nonneg fun _ hw => (H.highGraph_low (mem_filter.mp hw).1).2.2.1)

theorem Almost.highGraph_cost_nonneg (H : Almost n V) (G : ℕ) : 0 ≤ lowCost n V G :=
  sum_nonneg fun _ hw => (H.highGraph_low hw).2.2.2

/-! ### Partners with a large entry -/

/-- P_* = min(P_s, ⌊0.95Y⌋), so that ρ = 4/(3(P_*+1)). -/
def highGraphCutoff (Y Ps : ℕ) : ℕ := min Ps ⌊0.95*(Y:ℝ)⌋₊

theorem highGraph_rho (Y Ps : ℕ) : cutoffRho Y Ps = 4/(3*((highGraphCutoff Y Ps : ℝ)+1)) := rfl

theorem highGraph_cutoff_ge (hPs : 11 ≤ Ps) (hY : 64 ≤ Y) : 11 ≤ highGraphCutoff Y Ps := by
  refine le_min hPs (Nat.le_floor ?_)
  have : (64:ℝ) ≤ Y := by exact_mod_cast hY
  push_cast; linarith

/-- A low partner with R > 0.40 at V = u/n ≥ 2. Either V ≤ 1.9Y and some prime p ≤ P_s divides
both, or the first integer above V/2 exceeds P_* and divides w. -/
theorem highGraph_large (hM : MainBounds mainF) (hn : 0 < n) (hPs : 11 ≤ Ps) (hY : 64 ≤ Y)
    (hu : 2 ≤ (u:ℝ)/n) (hw : 0 < w) (hw' : (w:ℝ) ≤ 4*n/3)
    (hR : 0.40 < pairingR mainF 1 1 (pairingX n u w) (pairingY n u w)) :
    ((u:ℝ)/n ≤ 1.9*Y ∧ ∃ p ∈ (range (Ps+1)).filter Nat.Prime, p ∣ u ∧ p ∣ w) ∨
      highGraphCutoff Y Ps < ⌊(u:ℝ)/n/2⌋₊+1 ∧ ⌊(u:ℝ)/n/2⌋₊+1 ∣ w := by
  have hv : 0 < (u:ℝ)/n := by linarith
  have hu' : 0 < u := by
    by_contra! h
    obtain rfl := Nat.le_zero.mp h
    norm_num at hu
  have hG : (0:ℝ) < u.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_left w hu'
  obtain ⟨hx, hy⟩ := pairing_xy_pos hn hu' hw
  obtain ⟨ex, ey⟩ := highGraph_coords n u w
  have hwn : (w:ℝ)/n ≤ 4/3 := by rw [div_le_iff₀ hn]; linarith
  have hG1 : (1:ℝ) ≤ u.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_left w hu'
  have hy2 : (u:ℝ)/n < 2*(u.gcd w : ℝ) := by
    by_contra! h
    refine absurd hR (not_lt.mpr (hM.mixed _ _ hx ?_ ?_))
    · rw [ex, div_le_iff₀ hG]; linarith
    · rw [ey, le_div_iff₀ hG]; exact h
  have hP := highGraph_cutoff_ge hPs hY
  rcases le_or_gt (u.gcd w) (highGraphCutoff Y Ps) with hg|hg
  · left
    have hgY : (u.gcd w : ℝ) ≤ 0.95*Y := by
      have h := (Nat.cast_le (α := ℝ)).mpr (hg.trans (min_le_right _ _))
      exact h.trans (Nat.floor_le (by positivity))
    have hg1 : u.gcd w ≠ 1 := by
      intro h
      rw [h, Nat.cast_one] at hy2
      linarith
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hg1
    refine ⟨by linarith, p, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), hp⟩,
      hd.trans (Nat.gcd_dvd_left u w), hd.trans (Nat.gcd_dvd_right u w)⟩
    exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left w hu') hd).trans (hg.trans (min_le_left _ _))
  · right
    have h12 : (12:ℝ) ≤ u.gcd w := by exact_mod_cast hP.trans_lt hg
    obtain ⟨h1, h2, h3⟩ := highGraph_gcd hn hu' hw hw' (by linarith) (by linarith)
    rcases highGraph_two hv.le h1 h2 with h|⟨_, h5⟩
    · exact h ▸ ⟨hg, Nat.gcd_dvd_right u w⟩
    · exfalso
      have hm : 0.41 ≤ mainF (3/4*(2*(u.gcd w : ℝ) - u/n) - 1) :=
        ext_main_half.trans (highGraph_profile.mono (by linarith))
      have hq : (u.gcd w : ℝ)/(u/n) ≤ 0.6 := by rw [div_le_iff₀ hv]; linarith
      have hr : pairingR mainF 1 1 (pairingX n u w) (pairingY n u w) ≤ 0.6*0.59 :=
        h3.trans (mul_le_mul hq (by linarith)
          (by linarith [(highGraph_profile.range (3/4*(2*(u.gcd w : ℝ) - u/n) - 1)).2])
          (by norm_num))
      linarith

/-! ### One row -/

/-- The mass of the low partners with R ≤ 0.40 pays for the second part of B. -/
private theorem Almost.highGraph_shared (H : Almost n V) (hM : MainBounds mainF)
    (hPs : 11 ≤ Ps) (hY : 64 ≤ Y) (hu : 2 ≤ (u:ℝ)/n) {r₀ : ℝ} (hr : 0.55 ≤ r₀) :
    0.4*0.3734*(lowMass n V G - cutoffRho Y Ps - (if (u:ℝ)/n ≤ 1.9*Y then
        ∑ p ∈ (range (Ps+1)).filter Nat.Prime with p ∣ u, lowPrimeMass n V G p else 0) -
      lowCost n V G) ≤
    r₀*lowMass n V G + (∑ w ∈ lowQuotients n V G,
      max 0 (pairingR mainF 1 1 (pairingX n u w) (pairingY n u w) - r₀))/n -
      (∑ w ∈ lowQuotients n V G, pairingR mainF 1 1 (pairingX n u w) (pairingY n u w))/n := by
  have hn := H.nz
  set L := lowQuotients n V G with hLdef
  set R : ℕ → ℝ := fun w => pairingR mainF 1 1 (pairingX n u w) (pairingY n u w) with hRdef
  set Q := ((range (Ps+1)).filter Nat.Prime).filter (· ∣ u) with hQ
  set g := ⌊(u:ℝ)/n/2⌋₊+1 with hg
  let W : ℕ → ℝ := fun w => weight n V (G*w)
  have hpoint (w) (hw : w ∈ L) : 0.4*0.3734 ≤ (r₀ + max 0 (R w - r₀) - R w) +
      0.4*0.3734*((if highGraphCutoff Y Ps < g then (if g ∣ w then 1 else 0) else 0) +
        (if (u:ℝ)/n ≤ 1.9*Y then ∑ p ∈ Q, (if p ∣ w then W w else 0) else 0) +
        n*row n V (G*w)) := by
    obtain ⟨h0, hc, hW, hr'⟩ := H.highGraph_low hw
    have hW : 0 ≤ W w := hW
    have hrow : 0 ≤ n*row n V (G*w) := mul_nonneg hn.le hr'
    have i1 : 0 ≤ (if highGraphCutoff Y Ps < g then (if g ∣ w then (1:ℝ) else 0) else 0) := by
      split_ifs <;> norm_num
    have hterm : ∀ p ∈ Q, 0 ≤ (if p ∣ w then W w else 0) := fun p _ => by
      split_ifs; exacts [hW, le_rfl]
    have i2 : 0 ≤ (if (u:ℝ)/n ≤ 1.9*Y then ∑ p ∈ Q, (if p ∣ w then W w else 0) else 0) := by
      split_ifs; exacts [sum_nonneg hterm, le_rfl]
    have hs := le_max_right 0 (R w - r₀)
    have hs' := le_max_left 0 (R w - r₀)
    rcases le_or_gt (R w) 0.40 with h|h
    · linarith
    · rcases highGraph_large hM hn hPs hY hu h0 hc h with ⟨hV, p, hp, hpu, hpw⟩|⟨hP, hd⟩
      · have h1 := single_le_sum hterm (mem_filter.mpr ⟨hp, hpu⟩)
        rw [ite_eq_left hpw] at h1
        rw [ite_eq_left hV] at i2 ⊢
        have he : W w + n*row n V (G*w) = 1 := by unfold W weight; ring
        linarith
      · rw [ite_eq_left hP, ite_eq_left hd]
        linarith
  have hsum := sum_le_sum hpoint
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum L _ (0.4*0.3734), sum_add_distrib,
    sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum L _ n] at hsum
  have t1 : (∑ w ∈ L, (if highGraphCutoff Y Ps < g then (if g ∣ w then (1:ℝ) else 0) else 0))/n ≤
      cutoffRho Y Ps := by
    have hP0 : (0:ℝ) < (highGraphCutoff Y Ps : ℝ)+1 := by positivity
    rw [highGraph_rho]
    by_cases h : highGraphCutoff Y Ps < g
    · simp only [h, ite_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      refine (highGraph_count hn (Nat.succ_pos _) fun w hw =>
        ⟨(H.highGraph_low hw).1, (H.highGraph_low hw).2.1⟩).trans ?_
      rw [div_div]
      have : (highGraphCutoff Y Ps : ℝ)+1 ≤ g := by exact_mod_cast h
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    · simp only [h, ite_false, sum_const_zero, zero_div]
      positivity
  have t2 : (∑ w ∈ L, (if (u:ℝ)/n ≤ 1.9*Y then ∑ p ∈ Q, (if p ∣ w then W w else 0) else 0))/n =
      if (u:ℝ)/n ≤ 1.9*Y then ∑ p ∈ Q, lowPrimeMass n V G p else 0 := by
    split_ifs
    · rw [sum_comm, sum_div]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter, div_eq_inv_mul]
      rfl
    · rw [sum_const_zero, zero_div]
  have hsum := div_le_div_of_nonneg_right hsum hn.le
  have e1 : lowMass n V G = (L.card:ℝ)/n := rfl
  have e2 : lowCost n V G = ∑ w ∈ L, row n V (G*w) := rfl
  rw [← t2, e1, e2]
  have e3 : (n*∑ w ∈ L, row n V (G*w))/n = ∑ w ∈ L, row n V (G*w) := by field_simp
  have key := mul_le_mul_of_nonneg_left t1 (show (0:ℝ) ≤ 0.4*0.3734 by norm_num)
  rw [add_div, sub_div, add_div, mul_div_assoc (0.4*0.3734:ℝ), add_div, add_div, e3] at hsum
  have e4 : (L.card:ℝ)*(0.4*0.3734)/n = 0.4*0.3734*((L.card:ℝ)/n) := by ring
  have e5 : (L.card:ℝ)*r₀/n = r₀*((L.card:ℝ)/n) := by ring
  rw [e4, e5] at hsum
  linarith

/-- The saving in one high row, before (20b) is applied. -/
theorem Almost.highGraph_row_saving (H : Almost n V) (hM : MainBounds mainF) (hPs : 11 ≤ Ps)
    (hY : 64 ≤ Y) (h0 : 0 ≤ ℓ₀) (hl : ℓ₀ ≤ lowMass n V G) (hu : 4*n/3 < (u:ℝ)) {r₀ : ℝ}
    (hr : 0.55 ≤ r₀) :
    (∑ w ∈ lowQuotients n V G, pairingR mainF 1 1 (pairingX n u w) (pairingY n u w))/n ≤
      r₀*lowMass n V G + (∑ w ∈ lowQuotients n V G,
        max 0 (pairingR mainF 1 1 (pairingX n u w) (pairingY n u w) - r₀))/n -
      0.3734*(highPenalty n V G Y Ps ℓ₀ u - 0.4*lowCost n V G) := by
  have hn := H.nz
  have hv : 0 < (u:ℝ)/n := div_pos (lt_trans (by positivity) hu) hn
  have hC := H.highGraph_cost_nonneg G
  have hrow := highGraph_row (L := lowQuotients n V G) hn hu fun w hw =>
    ⟨(H.highGraph_low hw).1, (H.highGraph_low hw).2.1⟩
  have hshare := fun h => H.highGraph_shared (G := G) (u := u) hM hPs hY h hr
  set ℓ := lowMass n V G with hℓ
  change _ ≤ _*ℓ + _ at hrow
  set A := (∑ w ∈ lowQuotients n V G, pairingR mainF 1 1 (pairingX n u w) (pairingY n u w))/n
  set D := (∑ w ∈ lowQuotients n V G,
    max 0 (pairingR mainF 1 1 (pairingX n u w) (pairingY n u w) - r₀))/n with hD
  have hD0 : 0 ≤ D := div_nonneg (sum_nonneg fun _ _ => le_max_left _ _) hn.le
  have hA : A ≤ r₀*ℓ + D := by
    have h : ∑ w ∈ lowQuotients n V G, pairingR mainF 1 1 (pairingX n u w) (pairingY n u w) ≤
        ∑ w ∈ lowQuotients n V G, (r₀ +
          max 0 (pairingR mainF 1 1 (pairingX n u w) (pairingY n u w) - r₀)) :=
      sum_le_sum fun w _ => by
        linarith [le_max_right 0 (pairingR mainF 1 1 (pairingX n u w) (pairingY n u w) - r₀)]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h
    refine (div_le_div_of_nonneg_right h hn.le).trans_eq ?_
    rw [add_div, hℓ, lowMass, fracN]; ring
  set E := ∑ p ∈ (range (Ps+1)).filter Nat.Prime with p ∣ u, lowPrimeMass n V G p with hE
  have hE0 : 0 ≤ E := sum_nonneg fun p _ => H.highGraph_prime_nonneg G p
  have hpen : highPenalty n V G Y Ps ℓ₀ u = selectionProfile ℓ₀ (cutoffRho Y Ps) (u/n) -
      (if (u:ℝ)/n ≤ 1.9*Y then min (selectionProfile ℓ₀ (cutoffRho Y Ps) (u/n)) (0.4*E)
        else 0) := rfl
  have hB0 := highGraph_profile_nonneg ℓ₀ (cutoffRho Y Ps) (u/n)
  have hpB : highPenalty n V G Y Ps ℓ₀ u ≤ selectionProfile ℓ₀ (cutoffRho Y Ps) (u/n) := by
    rw [hpen]
    refine sub_le_self _ ?_
    split_ifs
    exacts [le_min hB0 (by positivity), le_rfl]
  -- It is enough to compare with each of the two parts of B.
  have hdef : selectionProfile ℓ₀ (cutoffRho Y Ps) (u/n) =
    max ((1/0.3734)*max 0 (0.30*ℓ₀ - (1.8*ℓ₀+0.80)/(u/n)))
      (if 2 ≤ (u:ℝ)/n then 0.4*max 0 (ℓ₀ - cutoffRho Y Ps) else 0) := rfl
  rcases le_total (if 2 ≤ (u:ℝ)/n then 0.4*max 0 (ℓ₀ - cutoffRho Y Ps) else 0)
      ((1/0.3734)*max 0 (0.30*ℓ₀ - (1.8*ℓ₀+0.80)/((u:ℝ)/n))) with h|h
  · rw [max_eq_left h] at hdef
    rw [hdef] at hpB
    rcases le_total (0.30*ℓ₀ - (1.8*ℓ₀+0.80)/((u:ℝ)/n)) 0 with h'|h'
    · rw [max_eq_left h', mul_zero] at hpB
      linarith
    · rw [max_eq_right h'] at hpB
      have hc : 0 ≤ (0.30 - 1.8/((u:ℝ)/n))*(ℓ - ℓ₀) := by
        refine mul_nonneg ?_ (sub_nonneg.mpr hl)
        by_contra! hneg
        have h2 : 0 < 0.80/((u:ℝ)/n) := by positivity
        have h3 := mul_nonpos_of_nonpos_of_nonneg hneg.le h0
        rw [add_div, mul_div_right_comm] at h'
        linarith
      rw [add_div, mul_div_right_comm] at hpB
      have hr' := mul_le_mul_of_nonneg_right hr (h0.trans hl)
      linarith
  · rw [max_eq_right h] at hdef
    by_cases h2 : 2 ≤ (u:ℝ)/n
    · rw [ite_eq_left h2] at hdef
      have hs := hshare h2
      rcases le_total (ℓ₀ - cutoffRho Y Ps) 0 with h'|h'
      · rw [hdef, max_eq_left h', mul_zero] at hpB
        linarith
      · rw [max_eq_right h'] at hdef
        by_cases h3 : (u:ℝ)/n ≤ 1.9*Y
        · rw [ite_eq_left h3] at hpen hs
          rcases min_choice (selectionProfile ℓ₀ (cutoffRho Y Ps) (u/n)) (0.4*E) with h4|h4
          · rw [h4, sub_self] at hpen
            linarith
          · rw [h4, hdef] at hpen
            rw [hpen]
            linarith
        · rw [ite_eq_right h3] at hs
          rw [hdef] at hpB
          linarith
    · rw [ite_eq_right h2] at hdef
      rw [hdef] at hpB
      linarith

/-- (24), for each column (r₀, e) of (20b). -/
theorem Almost.highGraph_mixed (H : Almost n V) (hM : MainBounds mainF) {A : ℝ → ℝ}
    (hL : LatticeBounds mainF A) (hPs : 11 ≤ Ps) (hY : 64 ≤ Y) (h0 : 0 ≤ ℓ₀)
    (hl : ℓ₀ ≤ lowMass n V G) {c : ℝ × ℝ} (hc : c ∈ mixedColumns) :
    (∑ u ∈ highQuotients n V G, ∑ w ∈ lowQuotients n V G,
      pairingR mainF 1 1 (pairingX n u w) (pairingY n u w))/n^2 ≤
      c.1*highMass n V G*lowMass n V G + c.2 + 0.05/n -
        0.3734/n * ∑ u ∈ highQuotients n V G, highPenalty n V G Y Ps ℓ₀ u +
        0.4*0.3734*highMass n V G*lowCost n V G := by
  have hn := H.nz
  have hr : 0.55 ≤ c.1 := by
    simp only [mixedColumns, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨hm, hN⟩ := H.card_scale
  have hmix := hL.mixed V.card n (highQuotients n V G) (lowQuotients n V G) hm hN
    (fun u hu => (mem_filter.mp hu).2)
    (fun w hw => ⟨(H.highGraph_low hw).1, (H.highGraph_low hw).2.1⟩) c hc
  have h := sum_le_sum fun u (hu : u ∈ highQuotients n V G) =>
    H.highGraph_row_saving hM hPs hY h0 hl (mem_filter.mp hu).2 hr
  have h := div_le_div_of_nonneg_right h hn.le
  rw [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, sum_sub_distrib, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← sum_div, ← sum_div, sub_div, add_div, div_div, div_div, ← sq] at h
  unfold highMass fracN
  set K : ℝ := ((highQuotients n V G).card : ℝ)
  set S := ∑ u ∈ highQuotients n V G, highPenalty n V G Y Ps ℓ₀ u
  have e1 : K*(c.1*lowMass n V G)/n = c.1*(K/n)*lowMass n V G := by ring
  have e2 : 0.3734*(S - K*(0.4*lowCost n V G))/n =
    0.3734/n*S - 0.4*0.3734*(K/n)*lowCost n V G := by ring
  rw [e1, e2] at h
  linarith

end LonelyRunner.Gain55
