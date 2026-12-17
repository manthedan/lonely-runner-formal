module

public import Gain55.EulerDefs
public import Gain55.LocalExpansion

@[expose] public section

/-!
The local factors of the Euler product in (33). The expansion at a prime p has the
coefficients `coeff` at the levels j = 0, 1, ... They are nonnegative and nonincreasing in
the position, they bound exp H_{pν}(x) from above, and their densities sum to at most `factor`.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55.EulerProduct

variable {E : EulerParams} {a : ℕ → ℝ} {p : ℕ}

/-! ### Elementary facts on the parameters -/

theorem gam_pos (hE : E.Valid a) : 0 < E.gam :=
  div_pos (by linarith [hE.d0_gt]) hE.den_pos

theorem Y_pos (hE : E.Valid a) : (0:ℝ) < E.Y := by
  have := hE.Y_mem.1
  exact_mod_cast (show 0 < E.Y by omega)

theorem x0_pos (hE : E.Valid a) : 0 < E.x0 := by
  have := Y_pos hE
  unfold EulerParams.x0
  positivity

theorem gam_log_nonneg (hE : E.Valid a) (p : ℕ) : 0 ≤ E.gam*Real.log p :=
  mul_nonneg (gam_pos hE).le (Real.log_natCast_nonneg p)

theorem full_mono (hE : E.Valid a) (p : ℕ) : Monotone (E.full p) := by
  intro i j hij
  unfold EulerParams.full
  have := (gam_pos hE).le
  gcongr

theorem low1_le_full (hE : E.Valid a) (p : ℕ) {j : ℕ} (hj : 1 ≤ j) : E.low1 p ≤ E.full p j := by
  refine le_trans ?_ (full_mono hE p hj)
  have hT := hE.T_pos
  have hb := hE.base_nonneg
  have h1 : E.T ≤ E.full p 1 := le_max_left _ _
  have h2 : E.base + E.gam*((1:ℕ)*Real.log p) ≤ E.full p 1 := le_max_right _ _
  have h3 := mul_nonneg hE.xi_mem.1 hT.le
  rw [Nat.cast_one, one_mul] at h2
  exact max_le (max_le (by linarith) (by linarith)) (by linarith)

theorem low_le_full (hE : E.Valid a) (p : ℕ) {j : ℕ} (hj : 1 ≤ j) : E.low p j ≤ E.full p j := by
  refine max_le (low1_le_full hE p hj) (le_trans ?_ (le_max_right _ _))
  linarith [hE.base_nonneg]

theorem low_mono (hE : E.Valid a) (p : ℕ) : Monotone (E.low p) := by
  intro i j hij
  unfold EulerParams.low
  have := (gam_pos hE).le
  gcongr

theorem low1_le_low (p j : ℕ) : E.low1 p ≤ E.low p j := le_max_left _ _

/-- The middle price is at most the full price, by the second condition in (27). -/
theorem mid_le_full (hE : E.Valid a) (hp : 0 < p) {j : ℕ} (hj : 1 ≤ j) :
    E.mid p j ≤ E.full p j := by
  refine max_le (low_le_full hE p hj) ?_
  have hY := Y_pos hE
  have hT := hE.T_pos
  have hg := gam_pos hE
  have hpj : (0:ℝ) < (p:ℝ)^j := by positivity
  have h27 : 0.732*(E.T + E.gam*Real.log (4/1.9)) ≤ E.T := by
    have := mul_le_mul_of_nonneg_left hE.mid_le hT.le
    have e : E.T*(0.732*(1 + E.gam/E.T*Real.log (4/1.9))) =
        0.732*(E.T + E.gam*Real.log (4/1.9)) := by field_simp
    linarith
  have hT1 : E.T ≤ E.full p j := le_max_left _ _
  have h2 : E.base + E.gam*(j*Real.log p) ≤ E.full p j := le_max_right _ _
  have hlog : 0 ≤ Real.log (4/1.9:ℝ) := Real.log_nonneg (by norm_num)
  have habs : |4*(p:ℝ)^j/E.x0| = 4*(p:ℝ)^j/E.x0 :=
    abs_of_pos (div_pos (by positivity) (x0_pos hE))
  rcases le_total (4*(p:ℝ)^j/E.x0) 1 with h|h
  · rw [(Real.posLog_eq_zero_iff _).2 (habs.le.trans h)]
    linarith [mul_nonneg hg.le hlog]
  · rw [Real.posLog_eq_log (h.trans habs.ge)]
    have e : 4*(p:ℝ)^j/E.x0 = (4/1.9)*((p:ℝ)^j/E.Y) := by
      unfold EulerParams.x0; field_simp
    have e2 : Real.log (4*(p:ℝ)^j/E.x0) = Real.log (4/1.9) + (j*Real.log p - Real.log E.Y) := by
      rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_div hpj.ne' hY.ne', Real.log_pow]
    rw [e2]
    have h3 : E.T + E.gam*(j*Real.log p - Real.log E.Y) ≤ E.full p j := by
      unfold EulerParams.base at h2
      linarith
    nlinarith

theorem small_of_pos {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    E.small p j x = if x ≤ 1.9*(p:ℝ)^j then E.full p j
      else if x ≤ 4*(p:ℝ)^j then E.mid p j else E.low p j := by
  rw [EulerParams.small, ite_eq_right (by omega)]

theorem low_le_small (hE : E.Valid a) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    E.low p j ≤ E.small p j x := by
  rw [small_of_pos hj]
  split_ifs
  · exact low_le_full hE p hj
  · exact le_max_left _ _
  · exact le_rfl

theorem small_le_full (hE : E.Valid a) (hp : 0 < p) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    E.small p j x ≤ E.full p j := by
  rw [small_of_pos hj]
  split_ifs
  · exact le_rfl
  · exact mid_le_full hE hp hj
  · exact low_le_full hE p hj

theorem small_antitone (hE : E.Valid a) (hp : 0 < p) {j : ℕ} (hj : 1 ≤ j) :
    Antitone (E.small p j) := by
  intro x y hxy
  by_cases hx : x ≤ 1.9*(p:ℝ)^j
  · rw [small_of_pos hj x, ite_eq_left hx]
    exact small_le_full hE hp hj y
  · have hy : ¬ y ≤ 1.9*(p:ℝ)^j := fun h => hx (hxy.trans h)
    rw [small_of_pos hj x, ite_eq_right hx]
    split_ifs with h
    · rw [small_of_pos hj y, ite_eq_right hy]
      split_ifs
      · exact le_rfl
      · exact le_max_left _ _
    · rw [small_of_pos hj y, ite_eq_right hy, ite_eq_right fun h' => h (hxy.trans h')]

/-- Near the origin the price is the full one. -/
theorem small_one (hp : 0 < p) {j : ℕ} (hj : 1 ≤ j) : E.small p j 1 = E.full p j := by
  have : (1:ℝ) ≤ (p:ℝ)^j := one_le_pow₀ (by exact_mod_cast hp)
  rw [small_of_pos hj, ite_eq_left (by linarith)]

theorem small_le_one (hE : E.Valid a) (hp : 0 < p) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    E.small p j x ≤ E.small p j 1 := by
  rw [small_one hp hj]
  exact small_le_full hE hp hj x

/-! ### The large prices -/

theorem large_one (p : ℕ) : E.large p 1 = E.full p 1 := by
  simp [EulerParams.large, EulerParams.inc]

theorem inc_nonneg (hE : E.Valid a) (p j : ℕ) : 0 ≤ E.inc p j := by
  unfold EulerParams.inc
  split_ifs
  · exact hE.T_pos.le.trans (le_max_left _ _)
  · exact le_rfl
  · exact gam_log_nonneg hE p

theorem large_mono (hE : E.Valid a) (p : ℕ) : Monotone (E.large p) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) fun i _ _ => inc_nonneg hE p i

/-- Past the level d_p^* the price grows by γ log p at each step. -/
theorem large_sub (p j : ℕ) (hj : 1 ≤ j) :
    E.large p j - E.full p 1 = (j - E.level p : ℕ)*(E.gam*Real.log p) := by
  induction j, hj using Nat.le_induction with
  | base =>
    have : 1 - E.level p = 0 := by
      have : 1 ≤ E.level p := le_max_left _ _
      omega
    rw [large_one, this]; simp
  | succ j hj ih =>
    have h1 : E.large p (j+1) = E.large p j + E.inc p (j+1) := by
      unfold EulerParams.large
      rw [sum_Icc_succ_top (by omega)]
    rw [h1, add_sub_right_comm, ih, EulerParams.inc, ite_eq_right (by omega)]
    split_ifs with h
    · rw [show j + 1 - E.level p = 0 by omega, show j - E.level p = 0 by omega]; simp
    · rw [show j + 1 - E.level p = j - E.level p + 1 by omega]; push_cast; ring

/-! ### The coefficients and the local factor -/

/-- The coefficient of the indicator of p^j in the expansion at p. -/
def coeff (E : EulerParams) (θ a : ℕ → ℝ) (p : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j+1, x =>
    if p ≤ E.Ps then
      priceIncrement (θ p) (a p) (E.low1 p) (fun i => E.small p (i+1)) (fun i => E.low p (i+1)) j x
    else
      priceIncrement (θ p) (a p) (E.full p 1) (fun i _ => E.large p (i+1))
        (fun i => E.large p (i+1)) j x

/-- The local factor V_p(x) at every prime. -/
def factor (E : EulerParams) (θ a : ℕ → ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  if p ≤ E.Ps then E.smallFactor (θ p) (a p) p x else E.largeFactor (θ p) (a p) p

variable {θ : ℕ → ℝ}

theorem coeff_bounds (hE : E.Valid a) (hp : p.Prime) (hθ : 0 ≤ θ p) (j : ℕ) :
    (∀ x ∈ Set.Ioi (0:ℝ), 0 ≤ coeff E θ a p j x) ∧
      AntitoneOn (coeff E θ a p j) (Set.Ioi 0) := by
  cases j with
  | zero => exact ⟨fun _ _ => zero_le_one, fun _ _ _ _ _ => le_rfl⟩
  | succ j =>
    by_cases h : p ≤ E.Ps
    · have key := priceIncrement_bounds (θ := θ p) (a := a p) (base := E.low1 p)
        (F := fun i => E.small p (i+1)) (A := fun i => E.low p (i+1)) hθ (hE.cap_nonneg p hp)
        (low1_le_low p 1) (fun i k hik => low_mono hE p (by omega))
        (fun i => (small_antitone hE hp.pos (by omega)).antitoneOn _)
        (fun i x _ => low_le_small hE (by omega) x) j
      simpa [coeff, h, AntitoneOn] using key
    · have key := priceIncrement_bounds (θ := θ p) (a := a p) (base := E.full p 1)
        (F := fun i _ => E.large p (i+1)) (A := fun i => E.large p (i+1)) hθ (hE.cap_nonneg p hp)
        (large_one p).ge (fun i k hik => large_mono hE p (by omega))
        (fun i _ _ _ _ _ => le_rfl) (fun i x _ => le_rfl) j
      simpa [coeff, h, AntitoneOn] using key

/-- The telescoping bound for exp H_{pν}(x). -/
theorem exp_expo_le (hE : E.Valid a) (hp : p.Prime) (n : ℕ) (x : ℝ) :
    Real.exp (E.expo θ a p n x) ≤ ∑ j ∈ range (n+1), coeff E θ a p j x := by
  cases n with
  | zero => simp [EulerParams.expo, coeff]
  | succ n =>
    rw [sum_range_succ', add_comm (∑ _ ∈ _, _)]
    by_cases h : p ≤ E.Ps
    · have key := priceFactor_le_expansion (F := fun i => E.small p (i+1))
        (A := fun i => E.low p (i+1)) (hE.cap_nonneg p hp) x
        (fun i => low_le_small hE (by omega) x) (θ p) (E.low1 p) n
      simpa [EulerParams.expo, coeff, h, priceFactor] using key
    · have key := priceFactor_le_expansion (F := fun i _ => E.large p (i+1))
        (A := fun i => E.large p (i+1)) (hE.cap_nonneg p hp) x
        (fun i => le_rfl) (θ p) (E.full p 1) n
      simpa [EulerParams.expo, coeff, h, priceFactor] using key

/-! ### The local series -/

theorem rpow_ratio_lt_one (hE : E.Valid a) (hp : p.Prime) : (p:ℝ)^(E.gam*a p-1) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith [hE.cap_lt p hp])

theorem low1_nonneg (hE : E.Valid a) (p : ℕ) : 0 ≤ E.low1 p :=
  (half_pos hE.T_pos).le.trans ((le_max_right _ _).trans (le_max_left _ _))

theorem exp_cap_mul (hp : 0 < p) (c : ℝ) (n : ℕ) :
    Real.exp (c*(n*(E.gam*Real.log p))) = ((p:ℝ)^(E.gam*c))^n := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp), ← Real.exp_natCast_mul]
  ring_nf

/-- The terms of the series in V_p(x) are nonnegative, with a geometric bound. -/
theorem small_term_bounds (hE : E.Valid a) (hp : p.Prime) (x : ℝ) (j : ℕ) :
    0 ≤ (Real.exp (a p*(E.small p (j+1) x - E.low1 p)) - E.floorPrev (a p) p j)/(p:ℝ)^(j+1) ∧
    (Real.exp (a p*(E.small p (j+1) x - E.low1 p)) - E.floorPrev (a p) p j)/(p:ℝ)^(j+1) ≤
      Real.exp (a p*(E.T+E.base))*((p:ℝ)^(E.gam*a p-1))^(j+1) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ha := hE.cap_nonneg p hp
  constructor
  · refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
    cases j with
    | zero => exact (Real.exp_pos _).le
    | succ j =>
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) ha)
      exact (low_mono hE p (Nat.le_succ _)).trans (low_le_small hE (by omega) x)
  · have hf : 0 ≤ E.floorPrev (a p) p j := by
      cases j with
      | zero => exact le_rfl
      | succ j => exact (Real.exp_pos _).le
    have hfull : E.full p (j+1) ≤ E.T + E.base + (j+1:ℕ)*(E.gam*Real.log p) := by
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) (j+1)) (gam_log_nonneg hE p)
      have e : E.gam*((j+1:ℕ)*Real.log p) = (j+1:ℕ)*(E.gam*Real.log p) := by ring
      refine max_le (by linarith [hE.base_nonneg]) (by linarith [hE.T_pos])
    have h1 : a p*(E.small p (j+1) x - E.low1 p) ≤
        a p*(E.T+E.base) + a p*((j+1:ℕ)*(E.gam*Real.log p)) := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ha
      linarith [small_le_full hE hp.pos (Nat.le_add_left 1 j) x, low1_nonneg hE p]
    rw [Real.rpow_sub_one hp0.ne', div_pow, mul_div_assoc', ← exp_cap_mul hp.pos, ← Real.exp_add]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_le_exp.mpr h1]) (by positivity)

theorem summable_geometric (hE : E.Valid a) (hp : p.Prime) (C : ℝ) :
    Summable fun j : ℕ => C*((p:ℝ)^(E.gam*a p-1))^(j+1) :=
  ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity)
    (rpow_ratio_lt_one hE hp))).mul_left C

/-- The series in V_p(x) converges. -/
theorem summable_small (hE : E.Valid a) (hp : p.Prime) (x : ℝ) :
    Summable fun j : ℕ =>
      (Real.exp (a p*(E.small p (j+1) x - E.low1 p)) - E.floorPrev (a p) p j)/(p:ℝ)^(j+1) :=
  (summable_geometric hE hp _).of_nonneg_of_le (fun j => (small_term_bounds hE hp x j).1)
    (fun j => (small_term_bounds hE hp x j).2)

theorem coeff_small (h : p ≤ E.Ps) (j : ℕ) (x : ℝ) :
    coeff E θ a p (j+1) x = Real.exp (θ p)*(Real.exp (a p*(E.small p (j+1) x - E.low1 p)) -
      E.floorPrev (a p) p j) - if j = 0 then 1 else 0 := by
  rw [coeff, ite_eq_left h]
  cases j with
  | zero => simp [priceIncrement, priceFactor, priceFloor, EulerParams.floorPrev, Real.exp_add]
  | succ j => simp [priceIncrement, priceFactor, priceFloor, EulerParams.floorPrev, Real.exp_add,
      mul_sub]

theorem hasSum_small (hE : E.Valid a) (hp : p.Prime) (h : p ≤ E.Ps) (x : ℝ) :
    HasSum (fun j => coeff E θ a p j x/(p:ℝ)^j) (E.smallFactor (θ p) (a p) p x) := by
  have h1 := ((summable_small hE hp x).hasSum.mul_left (Real.exp (θ p))).sub
    (hasSum_ite_eq 0 (1/(p:ℝ)))
  have h2 : HasSum (fun j => coeff E θ a p (j+1) x/(p:ℝ)^(j+1))
      (E.smallFactor (θ p) (a p) p x - 1) := by
    convert h1 using 1
    · funext j
      rw [coeff_small h]
      split_ifs with hj
      · subst hj; ring
      · ring
    · unfold EulerParams.smallFactor; ring
  rw [← hasSum_nat_add_iff' 1]
  simpa [coeff] using h2

theorem coeff_large_one (h : ¬ p ≤ E.Ps) (x : ℝ) :
    coeff E θ a p 1 x = Real.exp (θ p) - 1 := by
  simp [coeff, h, priceIncrement, priceFactor, priceFloor, large_one]

theorem coeff_large (hp : 0 < p) (h : ¬ p ≤ E.Ps) (j : ℕ) (x : ℝ) :
    coeff E θ a p (j+2) x = Real.exp (θ p)*(((p:ℝ)^(E.gam*a p))^(j+2-E.level p) -
      ((p:ℝ)^(E.gam*a p))^(j+1-E.level p)) := by
  rw [← exp_cap_mul hp, ← exp_cap_mul hp, ← large_sub p (j+2) (by omega),
    ← large_sub p (j+1) (by omega)]
  simp [coeff, h, priceIncrement, priceFactor, priceFloor, Real.exp_add, mul_sub]

theorem hasSum_large (hE : E.Valid a) (hp : p.Prime) (h : ¬ p ≤ E.Ps) (x : ℝ) :
    HasSum (fun j => coeff E θ a p j x/(p:ℝ)^j) (E.largeFactor (θ p) (a p) p) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hd : 1 ≤ E.level p := le_max_left _ _
  have hr := rpow_ratio_lt_one hE hp
  obtain ⟨d,hd'⟩ := Nat.exists_eq_add_of_le' hd
  rw [← hasSum_nat_add_iff' (E.level p+1)]
  have h0 : ∑ j ∈ range (E.level p+1), coeff E θ a p j x/(p:ℝ)^j = 1 + (Real.exp (θ p) - 1)/p := by
    rw [hd', sum_range_succ', sum_range_succ', sum_eq_zero, coeff_large_one h]
    · simp [coeff]; ring
    · intro i hi
      rw [mem_range] at hi
      rw [coeff_large hp.pos h, hd', show i+2-(d+1) = 0 by omega, show i+1-(d+1) = 0 by omega]
      simp
  rw [h0]
  have h1 := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left
    (Real.exp (θ p)*((p:ℝ)^(E.gam*a p) - 1)/(p:ℝ)^(E.level p+1))
  convert h1 using 1
  · funext i
    rw [show i+(E.level p+1) = (i+d+1)+1 by omega, hd', coeff_large hp.pos h, hd',
      show i+d+2-(d+1) = i+1 by omega, show i+d+1-(d+1) = i by omega, Real.rpow_sub_one hp0.ne',
      div_pow, show i+d+1+1 = (d+1+1)+i by omega, pow_add (p:ℝ) (d+1+1) i, pow_succ _ i]
    field_simp
  · unfold EulerParams.largeFactor EulerParams.largeBase
    rw [pow_succ]
    field_simp
    ring

/-- The densities of the expansion at p sum to the local factor, for p ≤ P_s and p > P_s. -/
theorem hasSum_factor (hE : E.Valid a) (hp : p.Prime) (x : ℝ) :
    HasSum (fun j => coeff E θ a p j x/(p:ℝ)^j) (factor E θ a p x) := by
  unfold factor
  split_ifs with h
  · exact hasSum_small hE hp h x
  · exact hasSum_large hE hp h x

/-- A finite part of the expansion has density at most the local factor. -/
theorem sum_coeff_le_factor (hE : E.Valid a) (hp : p.Prime) (hθ : 0 ≤ θ p) (K : Finset ℕ)
    {x : ℝ} (hx : 0 < x) : ∑ j ∈ K, coeff E θ a p j x/(p:ℝ)^j ≤ factor E θ a p x :=
  sum_le_hasSum K (fun j _ => div_nonneg ((coeff_bounds hE hp hθ j).1 x hx) (by positivity))
    (hasSum_factor hE hp x)

theorem one_le_factor (hE : E.Valid a) (hp : p.Prime) (hθ : 0 ≤ θ p) {x : ℝ} (hx : 0 < x) :
    1 ≤ factor E θ a p x := by
  simpa [coeff] using sum_coeff_le_factor (θ := θ) hE hp hθ {0} hx

/-- The local factor is nonincreasing in the position. -/
theorem factor_antitone (hE : E.Valid a) (hp : p.Prime) (hθ : 0 ≤ θ p) :
    AntitoneOn (factor E θ a p) (Set.Ioi 0) := fun x hx y hy hxy =>
  hasSum_le (fun j => div_le_div_of_nonneg_right ((coeff_bounds hE hp hθ j).2 hx hy hxy)
    (by positivity)) (hasSum_factor hE hp y) (hasSum_factor hE hp x)

/-- The largest value of a coefficient on the positive axis is its value at 1. -/
theorem coeff_le_one (hE : E.Valid a) (hp : p.Prime) (j : ℕ) (x : ℝ) :
    coeff E θ a p j x ≤ coeff E θ a p j 1 := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    simp only [coeff]
    split_ifs
    · refine sub_le_sub_right (Real.exp_le_exp.mpr (add_le_add le_rfl ?_)) _
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_right (small_le_one hE hp.pos (by omega) x) _) (hE.cap_nonneg p hp)
    · exact le_rfl

theorem factor_le_one (hE : E.Valid a) (hp : p.Prime) (x : ℝ) :
    factor E θ a p x ≤ factor E θ a p 1 :=
  hasSum_le (fun j => div_le_div_of_nonneg_right (coeff_le_one hE hp j x) (by positivity))
    (hasSum_factor hE hp x) (hasSum_factor hE hp 1)

theorem mem_smallPrimes : p ∈ E.smallPrimes ↔ p.Prime ∧ p ≤ E.Ps := by
  simp only [EulerParams.smallPrimes, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.one_le,h.2⟩,h.1⟩⟩

theorem one_le_smallFactor (hE : E.Valid a) (hp : p ∈ E.smallPrimes) (hθ : 0 ≤ θ p)
    {x : ℝ} (hx : 0 < x) : 1 ≤ E.smallFactor (θ p) (a p) p x := by
  simpa [factor, (mem_smallPrimes.1 hp).2] using one_le_factor hE (mem_smallPrimes.1 hp).1 hθ hx

theorem smallFactor_antitone (hE : E.Valid a) (hp : p ∈ E.smallPrimes) (hθ : 0 ≤ θ p) :
    AntitoneOn (E.smallFactor (θ p) (a p) p) (Set.Ioi 0) := by
  have h := factor_antitone hE (mem_smallPrimes.1 hp).1 hθ
  have e : factor E θ a p = E.smallFactor (θ p) (a p) p :=
    funext fun x => by simp [factor, (mem_smallPrimes.1 hp).2]
  rwa [e] at h

theorem smallFactor_le_one (hE : E.Valid a) (hp : p ∈ E.smallPrimes) (x : ℝ) :
    E.smallFactor (θ p) (a p) p x ≤ E.smallFactor (θ p) (a p) p 1 := by
  simpa [factor, (mem_smallPrimes.1 hp).2] using
    factor_le_one (θ := θ) hE (mem_smallPrimes.1 hp).1 x

/-! ### The factor at a large prime, for an arbitrary cap -/

theorem one_le_rpow_cap (hg : 0 ≤ E.gam) (hp : p.Prime) {c : ℝ} (hc : 0 ≤ c) :
    1 ≤ (p:ℝ)^(E.gam*c) :=
  Real.one_le_rpow (by exact_mod_cast hp.one_le) (mul_nonneg hg hc)

theorem rpow_cap_lt_one (hp : p.Prime) {c : ℝ} (hc : E.gam*c < 1) :
    (p:ℝ)^(E.gam*c-1) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

/-- B_p(a) ≥ 1. -/
theorem one_le_largeBase (hg : 0 ≤ E.gam) (hp : p.Prime) {c : ℝ} (hc : 0 ≤ c)
    (hc1 : E.gam*c < 1) : 1 ≤ E.largeBase c p := by
  have h1 := one_le_rpow_cap hg hp hc
  have h2 := rpow_cap_lt_one hp hc1
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by linarith) (by positivity))
    (by linarith))

/-- B_p(a) is nondecreasing in the cap. -/
theorem largeBase_mono (hg : 0 ≤ E.gam) (hp : p.Prime) {c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c')
    (hc1 : E.gam*c' < 1) : E.largeBase c p ≤ E.largeBase c' p := by
  have h1 := one_le_rpow_cap hg hp (hc.trans hcc)
  have h2 := rpow_cap_lt_one hp hc1
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have h3 := mul_le_mul_of_nonneg_left hcc hg
  have h4 := Real.rpow_le_rpow_of_exponent_le hp1 h3
  have h5 := Real.rpow_le_rpow_of_exponent_le hp1 (sub_le_sub_right h3 1)
  unfold EulerParams.largeBase
  exact add_le_add le_rfl (div_le_div₀ (mul_nonneg (by linarith) (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by linarith) (by linarith))

theorem largeFactor_le (t : ℝ) {c c' : ℝ}
    (h : E.largeBase c p ≤ E.largeBase c' p) : E.largeFactor t c p ≤ E.largeFactor t c' p :=
  add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right
    (mul_le_mul_of_nonneg_right h (Real.exp_pos t).le) 1) (Nat.cast_nonneg p))

theorem one_le_largeFactor (hg : 0 ≤ E.gam) (hp : p.Prime) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hc1 : E.gam*c < 1) : 1 ≤ E.largeFactor t c p :=
  le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le
    (one_le_largeBase hg hp hc hc1) (Real.one_le_exp ht))) (Nat.cast_nonneg p))

end LonelyRunner.Gain55.EulerProduct
