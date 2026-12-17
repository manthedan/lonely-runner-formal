module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section

/-!
The trapezoid estimate of Section 9, up to and including the error bound (37).

A function is piecewise linear here if it is continuous and affine near every point off a finite
set. Its representation by hinges is derived, not assumed, and the weights are the actual jumps of
the one-sided derivatives. One mesh interval and one hinge give the error `t(h-t)/2` by
integration. Summing over the mesh and the jumps gives the signed error, and the balance of upward
and downward jumps for compact support gives the bound `h²/8` times the upward total.

For the rows of (3) the upward totals are at most `V_F + α/r`, or `V_F` without the linear term.
`V_F` is identified with the total variation of the right derivative of `F`. The last part combines
these with the three grids and the constants `τ` to give (37).

The integral is left as `(2xy)⁻¹ ∫ H`. Its evaluation as `α 𝔼 min(1, (x/y)T_*)`, the bounds (36)
and the shift bound (38) are not treated here.
-/

open Filter Set MeasureTheory Topology
noncomputable section
namespace LonelyRunner.Gain55

/-! ### Piecewise linear functions and their derivative jumps -/

/-- Continuous, and affine in a neighborhood of every point off the finite set `S`. -/
def QuadPLOn (H : ℝ → ℝ) (S : Finset ℝ) : Prop :=
  Continuous H ∧ ∀ x ∉ S, ∃ m b : ℝ, ∀ᶠ y in 𝓝 x, H y = m * y + b

/-- Continuous piecewise linear with finitely many breaks. -/
def QuadPL (H : ℝ → ℝ) : Prop := ∃ S : Finset ℝ, QuadPLOn H S

/-- The jump of the derivative: right derivative minus left derivative. -/
def quadJump (H : ℝ → ℝ) (s : ℝ) : ℝ := derivWithin H (Ioi s) s - derivWithin H (Iio s) s

/-- The sum of the upward derivative jumps. -/
def quadUp (H : ℝ → ℝ) : ℝ := ∑ᶠ s, max 0 (quadJump H s)

/-- The sum of the absolute derivative jumps, `V_F` in the paper. -/
def quadVar (H : ℝ → ℝ) : ℝ := ∑ᶠ s, |quadJump H s|

/-- On the side `A` of `x`, near `x`, the function is affine with slope `m`. -/
private def Slope (A : Set ℝ) (H : ℝ → ℝ) (x m : ℝ) : Prop :=
  ∀ᶠ y in 𝓝[A] x, H y = H x + m * (y - x)

private theorem Slope.hasDeriv {A : Set ℝ} {H : ℝ → ℝ} {x m : ℝ} (h : Slope A H x m) :
    HasDerivWithinAt H m A x := by
  have h1 : HasDerivWithinAt (fun y => H x + m * (y - x)) m A x := by
    simpa using! (((hasDerivAt_id x).sub_const x).const_mul m).const_add (H x)
      |>.hasDerivWithinAt
  exact h1.congr_of_eventuallyEq h (by simp)

private theorem jump_eq {H : ℝ → ℝ} {s m l : ℝ} (hr : Slope (Ioi s) H s m)
    (hl : Slope (Iio s) H s l) : quadJump H s = m - l := by
  rw [quadJump, hr.hasDeriv.derivWithin (uniqueDiffWithinAt_Ioi s),
    hl.hasDeriv.derivWithin (uniqueDiffWithinAt_Iio s)]

private theorem Slope.congr {A : Set ℝ} {f g : ℝ → ℝ} {x m : ℝ} (h : Slope A f x m)
    (he : ∀ᶠ y in 𝓝[A] x, g y = f y) (hx : g x = f x) : Slope A g x m := by
  filter_upwards [h, he] with y h1 h2
  rw [h2, h1, hx]

private theorem Slope.sub {A : Set ℝ} {f g : ℝ → ℝ} {x m l : ℝ} (hf : Slope A f x m)
    (hg : Slope A g x l) : Slope A (fun y => f y - g y) x (m - l) := by
  filter_upwards [hf, hg] with y h1 h2
  rw [h1, h2]; ring

private theorem Slope.sum {A : Set ℝ} {S : Finset ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ} {m v : ℝ → ℝ}
    (hf : ∀ s ∈ S, Slope A (f s) x (m s)) :
    Slope A (fun y => ∑ s ∈ S, v s * f s y) x (∑ s ∈ S, v s * m s) := by
  have h := (Filter.eventually_all_finset S).mpr hf
  filter_upwards [h] with y hy
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hy s hs]; ring

private theorem Slope.of_affine {H : ℝ → ℝ} {x m b : ℝ}
    (h : ∀ᶠ y in 𝓝 x, H y = m * y + b) (A : Set ℝ) : Slope A H x m := by
  filter_upwards [nhdsWithin_le_nhds h] with y hy
  rw [hy, h.self_of_nhds]; ring

private theorem Slope.join {H : ℝ → ℝ} {x m : ℝ} (hr : Slope (Ioi x) H x m)
    (hl : Slope (Iio x) H x m) : ∀ᶠ y in 𝓝 x, H y = m * y + (H x - m * x) := by
  rw [Slope, eventually_nhdsWithin_iff] at hr hl
  filter_upwards [hr, hl] with y h1 h2
  rcases lt_trichotomy y x with h | h | h
  · rw [h2 h]; ring
  · rw [h]; ring
  · rw [h1 h]; ring

private theorem Slope.nonneg {H : ℝ → ℝ} {x m : ℝ} (h : Slope (Ioi x) H x m)
    (hm : Monotone H) : 0 ≤ m := by
  obtain ⟨y, hy, hxy⟩ := (h.and self_mem_nhdsWithin).exists
  have hxy : x < y := hxy
  by_contra! hc
  nlinarith [hm hxy.le, mul_neg_of_neg_of_pos hc (sub_pos.mpr hxy)]

/-- Local affinity on a connected open set is global affinity. -/
private theorem affine_of_local {H : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hc : IsPreconnected U) (h : ∀ x ∈ U, ∃ m b : ℝ, ∀ᶠ y in 𝓝 x, H y = m * y + b) :
    ∃ m b : ℝ, ∀ y ∈ U, H y = m * y + b := by
  have hd (m b x : ℝ) : HasDerivAt (fun y => m * y + b) m x := by
    simpa using! ((hasDerivAt_id x).const_mul m).add_const b
  have h1 : ∀ x ∈ U, HasDerivAt (deriv H) 0 x := by
    intro x hx
    obtain ⟨m, b, hmb⟩ := h x hx
    refine (hasDerivAt_const x m).congr_of_eventuallyEq ?_
    filter_upwards [hmb.eventually_nhds] with y hy
    exact ((hd m b y).congr_of_eventuallyEq hy).deriv
  obtain ⟨m, hm⟩ := hU.exists_is_const_of_deriv_eq_zero hc
    (fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt) (fun x hx => (h1 x hx).deriv)
  have h2 : ∀ x ∈ U, HasDerivAt (fun y => H y - m * y) 0 x := by
    intro x hx
    obtain ⟨l, b, hlb⟩ := h x hx
    have h3 := (hd l b x).congr_of_eventuallyEq hlb
    rw [← h3.deriv.symm.trans (hm x hx)]
    simpa using! h3.sub ((hasDerivAt_id x).const_mul l)
  obtain ⟨b, hb⟩ := hU.exists_is_const_of_deriv_eq_zero hc
    (fun x hx => (h2 x hx).differentiableAt.differentiableWithinAt) (fun x hx => (h2 x hx).deriv)
  exact ⟨m, b, fun y hy => by linarith [hb y hy]⟩

private theorem eventually_off (S : Finset ℝ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, y ≠ x → y ∉ S := by
  have h : ((S.erase x : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 x :=
    (S.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [h] with y hy hne hS
  exact hy (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hS⟩))

private theorem QuadPLOn.right {H : ℝ → ℝ} {S : Finset ℝ} (hH : QuadPLOn H S) (x : ℝ) :
    ∃ m, Slope (Ioi x) H x m := by
  have h : {y | y ∉ S} ∈ 𝓝[>] x := by
    filter_upwards [nhdsWithin_le_nhds (eventually_off S x), self_mem_nhdsWithin] with y h1 h2
    exact h1 (ne_of_gt h2)
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨m, b, hmb⟩ := affine_of_local isOpen_Ioo isPreconnected_Ioo (fun y hy => hH.2 y (hs hy))
  have hev : ∀ᶠ y in 𝓝[>] x, H y = m * y + b := by
    filter_upwards [Ioo_mem_nhdsGT hu] with y hy using hmb y hy
  have hx : H x = m * x + b := by
    have h1 : Tendsto H (𝓝[>] x) (𝓝 (H x)) := (hH.1.tendsto x).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun y => m * y + b) (𝓝[>] x) (𝓝 (m * x + b)) :=
      ((by fun_prop : Continuous fun y : ℝ => m * y + b).tendsto x).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 (h2.congr' (hev.mono fun y hy => hy.symm))
  refine ⟨m, ?_⟩
  filter_upwards [hev] with y hy
  rw [hy, hx]; ring

private theorem QuadPLOn.left {H : ℝ → ℝ} {S : Finset ℝ} (hH : QuadPLOn H S) (x : ℝ) :
    ∃ m, Slope (Iio x) H x m := by
  have h : {y | y ∉ S} ∈ 𝓝[<] x := by
    filter_upwards [nhdsWithin_le_nhds (eventually_off S x), self_mem_nhdsWithin] with y h1 h2
    exact h1 (ne_of_lt h2)
  obtain ⟨u, hu, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  obtain ⟨m, b, hmb⟩ := affine_of_local isOpen_Ioo isPreconnected_Ioo (fun y hy => hH.2 y (hs hy))
  have hev : ∀ᶠ y in 𝓝[<] x, H y = m * y + b := by
    filter_upwards [Ioo_mem_nhdsLT hu] with y hy using hmb y hy
  have hx : H x = m * x + b := by
    have h1 : Tendsto H (𝓝[<] x) (𝓝 (H x)) := (hH.1.tendsto x).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun y => m * y + b) (𝓝[<] x) (𝓝 (m * x + b)) :=
      ((by fun_prop : Continuous fun y : ℝ => m * y + b).tendsto x).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 (h2.congr' (hev.mono fun y hy => hy.symm))
  refine ⟨m, ?_⟩
  filter_upwards [hev] with y hy
  rw [hy, hx]; ring

private theorem QuadPLOn.jump_off {H : ℝ → ℝ} {S : Finset ℝ} (hH : QuadPLOn H S) {x : ℝ}
    (hx : x ∉ S) : quadJump H x = 0 := by
  obtain ⟨m, b, h⟩ := hH.2 x hx
  rw [jump_eq (Slope.of_affine h _) (Slope.of_affine h _), sub_self]

private theorem QuadPLOn.finsum {H : ℝ → ℝ} {S : Finset ℝ} (hH : QuadPLOn H S) {g : ℝ → ℝ}
    (hg : g 0 = 0) : ∑ᶠ s, g (quadJump H s) = ∑ s ∈ S, g (quadJump H s) := by
  refine finsum_eq_sum_of_support_subset _ fun s hs => ?_
  by_contra h
  exact hs (by simp only [hH.jump_off h, hg])

/-- The hinge with its corner at `s`. Its derivative has a single upward jump, of size one. -/
def quadHinge (s x : ℝ) : ℝ := max 0 (x - s)

private theorem hinge_right (s x : ℝ) :
    Slope (Ioi x) (quadHinge s) x (if s ≤ x then 1 else 0) := by
  split_ifs with h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : x < y := hy
    rw [quadHinge, quadHinge, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · push Not at h
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with y hy
    have hy : y < s := hy
    rw [quadHinge, quadHinge, max_eq_left (by linarith), max_eq_left (by linarith)]; ring

private theorem hinge_left (s x : ℝ) :
    Slope (Iio x) (quadHinge s) x (if s < x then 1 else 0) := by
  split_ifs with h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with y hy
    have hy : s < y := hy
    rw [quadHinge, quadHinge, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · push Not at h
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : y < x := hy
    rw [quadHinge, quadHinge, max_eq_left (by linarith), max_eq_left (by linarith)]; ring

/-- A continuous piecewise linear function vanishing near `-∞` is the sum of hinges at its
breaks, weighted by its derivative jumps. No representation is assumed. -/
theorem quad_hinge_expansion {H : ℝ → ℝ} {S : Finset ℝ} (hH : QuadPLOn H S)
    (hz : ∀ᶠ x in atBot, H x = 0) (x : ℝ) :
    H x = ∑ s ∈ S, quadJump H s * quadHinge s x := by
  have hloc : ∀ x ∈ (univ : Set ℝ), ∃ m b : ℝ, ∀ᶠ y in 𝓝 x,
      H y - ∑ s ∈ S, quadJump H s * quadHinge s y = m * y + b := by
    intro x _
    obtain ⟨m, hm⟩ := hH.right x
    obtain ⟨l, hl⟩ := hH.left x
    have hr' := hm.sub (Slope.sum (S := S) (v := quadJump H) fun s _ => hinge_right s x)
    have hl' := hl.sub (Slope.sum (S := S) (v := quadJump H) fun s _ => hinge_left s x)
    have he : l - ∑ s ∈ S, quadJump H s * (if s < x then 1 else 0) =
        m - ∑ s ∈ S, quadJump H s * (if s ≤ x then 1 else 0) := by
      have h1 : ∑ s ∈ S, quadJump H s * (if s ≤ x then 1 else 0) -
          ∑ s ∈ S, quadJump H s * (if s < x then 1 else 0) = quadJump H x := by
        rw [← Finset.sum_sub_distrib]
        have h2 : ∀ s ∈ S, quadJump H s * (if s ≤ x then 1 else 0) -
            quadJump H s * (if s < x then 1 else 0) = if s = x then quadJump H x else 0 := by
          intro s _
          rcases lt_trichotomy s x with h | h | h
          · simp [h, h.le, h.ne]
          · simp [h]
          · simp [h.not_ge, h.not_gt, h.ne']
        rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
        split_ifs with h
        · rfl
        · exact (hH.jump_off h).symm
      rw [jump_eq hm hl] at h1
      linarith
    rw [he] at hl'
    exact ⟨_, _, hr'.join hl'⟩
  obtain ⟨m, b, hmb⟩ := affine_of_local isOpen_univ isPreconnected_univ hloc
  have hev : ∀ᶠ x in atBot, m * x + b = 0 := by
    have h1 : ∀ᶠ x in atBot, ∀ s ∈ S, x ≤ s :=
      (Filter.eventually_all_finset S).mpr fun s _ => eventually_le_atBot s
    filter_upwards [hz, h1] with x hx hs
    rw [← hmb x (mem_univ x), hx, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun s h => ?_
    rw [quadHinge, max_eq_left (by linarith [hs s h]), mul_zero]
  obtain ⟨a, ha⟩ := eventually_atBot.mp hev
  have h1 := ha a le_rfl
  have h2 := ha (a - 1) (by linarith)
  have hm : m = 0 := by linarith
  have hb : b = 0 := by rw [hm] at h1; linarith
  have := hmb x (mem_univ x)
  rw [hm, hb] at this
  linarith

/-- The right slope is the sum of the jumps to the left, inclusive. -/
private theorem right_slope_eq {H : ℝ → ℝ} {S : Finset ℝ} (hH : QuadPLOn H S)
    (hz : ∀ᶠ x in atBot, H x = 0) {x m : ℝ} (hm : Slope (Ioi x) H x m) :
    m = ∑ s ∈ S with s ≤ x, quadJump H s := by
  have h := (Slope.sum (S := S) (v := quadJump H) fun s _ => hinge_right s x).congr
    (g := H) (Eventually.of_forall (quad_hinge_expansion hH hz)) (quad_hinge_expansion hH hz x)
  have h1 := (uniqueDiffWithinAt_Ioi x).eq_deriv _ hm.hasDeriv h.hasDeriv
  simpa [Finset.sum_filter] using h1

/-- Compact support makes the upward and downward derivative jumps balance. -/
theorem quad_jump_sum {H : ℝ → ℝ} {S : Finset ℝ} (hH : QuadPLOn H S)
    (hc : HasCompactSupport H) : ∑ s ∈ S, quadJump H s = 0 := by
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact, cocompact_eq_atBot_atTop,
    EventuallyEq, eventually_sup] at hc
  have h1 : ∀ᶠ x in atTop, ∀ s ∈ S, s ≤ x :=
    (Filter.eventually_all_finset S).mpr fun s _ => eventually_ge_atTop s
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hc.2.and h1)
  have key : ∀ x, b ≤ x → ∑ s ∈ S, quadJump H s * (x - s) = 0 := by
    intro x hx
    rw [← show H x = 0 from (hb x hx).1, quad_hinge_expansion hH hc.1 x]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [quadHinge, max_eq_right (by linarith [(hb x hx).2 s hs])]
  have h2 := key b le_rfl
  have h3 := key (b + 1) (by linarith)
  rw [← sub_eq_zero.mpr (h3.trans h2.symm), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

private theorem jump_balance {H : ℝ → ℝ} {S : Finset ℝ} (hH : QuadPLOn H S)
    (hc : HasCompactSupport H) :
    ∑ s ∈ S, max 0 (-quadJump H s) = ∑ s ∈ S, max 0 (quadJump H s) := by
  have h1 : ∑ s ∈ S, max 0 (quadJump H s) - ∑ s ∈ S, max 0 (-quadJump H s) =
      ∑ s ∈ S, quadJump H s := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases le_total 0 (quadJump H s) with h | h
    · rw [max_eq_left (neg_nonpos.mpr h), max_eq_right h, sub_zero]
    · rw [max_eq_right (neg_nonneg.mpr h), max_eq_left h]; ring
  linarith [quad_jump_sum hH hc]

/-- The upward and downward totals agree for compact support. -/
theorem quad_jump_balance {H : ℝ → ℝ} (hH : QuadPL H) (hc : HasCompactSupport H) :
    ∑ᶠ s, max 0 (-quadJump H s) = quadUp H := by
  obtain ⟨S, hS⟩ := hH
  rw [quadUp, hS.finsum (g := fun v => max 0 (-v)) (by simp),
    hS.finsum (g := fun v => max 0 v) (by simp), jump_balance hS hc]

/-- The variation of a step function is the sum of its absolute jumps. -/
private theorem step_variation (v : ℝ → ℝ) (S : Finset ℝ) :
    eVariationOn (fun x => ∑ s ∈ S with s ≤ x, v s) univ =
      ENNReal.ofReal (∑ s ∈ S, |v s|) := by
  induction S using Finset.induction_on_max with
  | empty =>
    simp only [Finset.filter_empty, Finset.sum_empty, ENNReal.ofReal_zero]
    exact eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    have h1 : ∀ᶠ m in 𝓝[<] a, ∀ s ∈ S, s ≤ m :=
      (Filter.eventually_all_finset S).mpr fun s hs =>
        nhdsWithin_le_nhds (Ici_mem_nhds (ha s hs))
    obtain ⟨m, hm, hma⟩ := (h1.and self_mem_nhdsWithin).exists
    have hma : m < a := hma
    have hcut (f : ℝ → ℝ) : eVariationOn f univ =
        eVariationOn f (Iic m) + eVariationOn f (Ici m) := by
      rw [← Iic_union_Ici (a := m)]
      exact eVariationOn.union f isGreatest_Iic isLeast_Ici
    have hfull (x : ℝ) (hx : m ≤ x) : ∑ s ∈ S with s ≤ x, v s = ∑ s ∈ S, v s := by
      rw [Finset.filter_true_of_mem fun s hs => (hm s hs).trans hx]
    have hconst : eVariationOn (fun x => ∑ s ∈ S with s ≤ x, v s) (Ici m) = 0 := by
      refine eVariationOn.constant_on ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp only [hfull x hx, hfull y hy]
    rw [hcut, hconst, add_zero] at ih
    have hleft : eVariationOn (fun x => ∑ s ∈ insert a S with s ≤ x, v s) (Iic m) =
        eVariationOn (fun x => ∑ s ∈ S with s ≤ x, v s) (Iic m) := by
      refine eVariationOn.congr fun x hx => ?_
      have hx : x ≤ m := hx
      simp only [Finset.filter_insert, not_le.mpr (hx.trans_lt hma), ite_false]
    let φ : ℝ → ℝ := fun x => if a ≤ x then 1 else 0
    let k : ℝ → ℝ := fun u => ∑ s ∈ S, v s + v a * u
    have hφ : MonotoneOn φ (Ici m) := by
      intro x _ y _ hxy
      simp only [φ]
      split_ifs with h2 h3
      · exact le_rfl
      · exact absurd (h2.trans hxy) h3
      · exact zero_le_one
      · exact le_rfl
    have himage : φ '' Ici m = {0, 1} := by
      ext u
      constructor
      · rintro ⟨x, _, rfl⟩
        simp only [φ]
        split_ifs <;> simp
      · rintro (rfl | rfl)
        · exact ⟨m, self_mem_Ici, by simp [φ, hma]⟩
        · exact ⟨a, hma.le, by simp [φ]⟩
    have hright : eVariationOn (fun x => ∑ s ∈ insert a S with s ≤ x, v s) (Ici m) =
        ENNReal.ofReal |v a| := by
      rw [eVariationOn.congr (g := k ∘ φ) ?_, eVariationOn.comp_eq_of_monotoneOn k φ hφ, himage,
        eVariationOn.pair, edist_dist, Real.dist_eq]
      · simp [k]
      · intro x hx
        simp only [Function.comp_apply, k, φ, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.sum_insert (by simp [haS]), hfull x hx]; ring
        · rw [hfull x hx]; ring
    rw [hcut, hleft, ih, hright, Finset.sum_insert haS, add_comm,
      ENNReal.ofReal_add (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)]

/-- `quadVar F` is the total variation on the line of the (right) derivative of `F`, including
the endpoint jumps of a profile extended by constants. -/
theorem quad_variation {F : ℝ → ℝ} (hF : QuadPL F) (hz : ∀ᶠ x in atBot, F x = 0) :
    eVariationOn (fun x => derivWithin F (Ioi x) x) univ = ENNReal.ofReal (quadVar F) := by
  obtain ⟨S, hS⟩ := hF
  have h : (fun x => derivWithin F (Ioi x) x) =
      fun x => ∑ s ∈ S with s ≤ x, quadJump F s := by
    funext x
    obtain ⟨m, hm⟩ := hS.right x
    rw [hm.hasDeriv.derivWithin (uniqueDiffWithinAt_Ioi x), right_slope_eq hS hz hm]
  rw [h, step_variation, quadVar, hS.finsum (g := fun v => |v|) abs_zero]

/-! ### The trapezoid rule -/

/-- Trapezoid minus integral on the mesh interval `[u, u+h]`. -/
def quadCell (H : ℝ → ℝ) (h u : ℝ) : ℝ := h * (H u + H (u + h)) / 2 - ∫ x in u..u + h, H x

/-- The error from a unit jump at distance `t` from the left end of a mesh interval. -/
def quadKernel (h t : ℝ) : ℝ := if 0 ≤ t ∧ t ≤ h then t * (h - t) / 2 else 0

theorem quadKernel_nonneg (h t : ℝ) : 0 ≤ quadKernel h t := by
  rw [quadKernel]
  split_ifs with H
  · exact div_nonneg (mul_nonneg H.1 (sub_nonneg.mpr H.2)) zero_le_two
  · exact le_rfl

theorem quadKernel_le (h t : ℝ) : quadKernel h t ≤ h ^ 2 / 8 := by
  rw [quadKernel]
  split_ifs
  · nlinarith [sq_nonneg (h - 2 * t)]
  · positivity

private theorem hinge_cont (s : ℝ) : Continuous (quadHinge s) := by
  unfold quadHinge; fun_prop

/-- The local hinge error, by integration: `t(h-t)/2` if the corner is at distance `t` from the
left end of the mesh interval, and zero if the corner is outside the interval. -/
theorem quad_hinge_cell {h : ℝ} (hh : 0 ≤ h) (s u : ℝ) :
    quadCell (quadHinge s) h u = quadKernel h (s - u) := by
  have hi (a b : ℝ) : IntervalIntegrable (quadHinge s) volume a b :=
    (hinge_cont s).intervalIntegrable a b
  have hzero (a b : ℝ) (hab : a ≤ b) (hb : b ≤ s) : ∫ x in a..b, quadHinge s x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact max_eq_left (by linarith [hx.2])
  have hlin (a b : ℝ) (hab : a ≤ b) (ha : s ≤ a) :
      ∫ x in a..b, quadHinge s x = ((b - s) ^ 2 - (a - s) ^ 2) / 2 := by
    rw [intervalIntegral.integral_congr (g := fun x => x - s),
      intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact max_eq_right (by linarith [hx.1])
  rw [quadCell, quadKernel]
  split_ifs with H
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi u s) (hi s (u + h)),
      hzero u s (by linarith) le_rfl, hlin s (u + h) (by linarith) le_rfl, quadHinge, quadHinge,
      max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rcases lt_or_ge s u with h1 | h1
    · rw [hlin u (u + h) (by linarith) h1.le, quadHinge, quadHinge,
        max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · have h2 : u + h < s := by
        by_contra! h2
        exact H ⟨by linarith, by linarith⟩
      rw [hzero u (u + h) (by linarith) h2.le, quadHinge, quadHinge,
        max_eq_left (by linarith), max_eq_left (by linarith)]
      ring

/-- A corner contributes in one mesh interval only. -/
private theorem hasSum_kernel {h : ℝ} (hh : 0 < h) (s c : ℝ) :
    HasSum (fun j : ℤ => quadKernel h (s - (c + j * h)))
      (quadKernel h (h * Int.fract ((s - c) / h))) := by
  have he : h * Int.fract ((s - c) / h) = s - (c + (⌊(s - c) / h⌋ : ℤ) * h) := by
    rw [Int.fract]; field_simp; ring
  rw [he]
  refine hasSum_single _ fun j hj => ?_
  rw [quadKernel]
  split_ifs with H
  · rcases H.2.lt_or_eq with h1 | h1
    · refine absurd (Int.floor_eq_iff.mpr ⟨?_, ?_⟩).symm hj
      · rw [le_div_iff₀ hh]; linarith [H.1]
      · rw [div_lt_iff₀ hh]; linarith
    · rw [h1]; ring
  · rfl

private theorem samples_finite {H : ℝ → ℝ} (hc : HasCompactSupport H) {h : ℝ} (hh : 0 < h)
    (c : ℝ) : (Function.support fun j : ℤ => H (c + j * h)).Finite := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine (Set.finite_Icc ⌈(-R - c) / h⌉ ⌊(R - c) / h⌋).subset fun j hj => ?_
  have h1 := hR (subset_tsupport H hj)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at h1
  constructor
  · rw [Int.ceil_le, div_le_iff₀ hh]; linarith [h1.1]
  · rw [Int.le_floor, le_div_iff₀ hh]; linarith [h1.2]

/-- For compact support the cell errors add up to the error on the whole line. -/
private theorem hasSum_cells {H : ℝ → ℝ} (hcont : Continuous H) (hc : HasCompactSupport H)
    {h : ℝ} (hh : 0 < h) (c : ℝ) :
    HasSum (fun j : ℤ => quadCell H h (c + j * h))
      (h * ∑' j : ℤ, H (c + j * h) - ∫ x, H x) := by
  have h1 : HasSum (fun j : ℤ => H (c + j * h)) (∑' j : ℤ, H (c + j * h)) :=
    (summable_of_hasFiniteSupport (samples_finite hc hh c)).hasSum
  have h2 : HasSum (fun j : ℤ => H (c + j * h + h)) (∑' j : ℤ, H (c + j * h)) := by
    have := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h1
    refine this.congr_fun fun j => ?_
    simp only [Function.comp_apply, Equiv.coe_addRight]
    push_cast
    congr 1; ring
  have hi : Integrable H := hcont.integrable_of_hasCompactSupport hc
  have h3 : HasSum (fun j : ℤ => ∫ x in c + j * h..c + j * h + h, H x) (∫ x, H x) := by
    have hf : Integrable fun t => H (c + t * h) :=
      (hi.comp_add_left c).comp_mul_right' hh.ne'
    have h4 := (hf.hasSum_intervalIntegral 0).mul_left h
    have h5 : h * ∫ t, H (c + t * h) = ∫ x, H x := by
      rw [Measure.integral_comp_mul_right (fun x => H (c + x)) h, abs_of_pos (inv_pos.mpr hh),
        integral_add_left_eq_self, smul_eq_mul, mul_inv_cancel_left₀ hh.ne']
    rw [h5] at h4
    refine h4.congr_fun fun j => ?_
    have h6 := intervalIntegral.smul_integral_comp_add_mul (a := (j : ℝ)) (b := (j : ℝ) + 1) H h c
    simp only [smul_eq_mul] at h6
    simp only [zero_add, mul_comm _ h]
    rw [h6]
    congr 1; ring
  have h7 := (((h1.add h2).mul_left (h / 2)).sub h3).congr_fun
    (g := fun j : ℤ => quadCell H h (c + j * h)) fun j => by rw [quadCell]; ring
  convert! h7 using 1; ring

/-- The signed error of the trapezoid rule on the mesh `c + hℤ`: a derivative jump `v` at distance
`t` from the left end of its mesh interval contributes `v t (h - t) / 2`. -/
theorem quad_trapezoid_signed {H : ℝ → ℝ} {S : Finset ℝ} (hH : QuadPLOn H S)
    (hc : HasCompactSupport H) {h : ℝ} (hh : 0 < h) (c : ℝ) :
    h * ∑' j : ℤ, H (c + j * h) - ∫ x, H x =
      ∑ s ∈ S, quadJump H s *
        (h * Int.fract ((s - c) / h) * (h - h * Int.fract ((s - c) / h)) / 2) := by
  have hz : ∀ᶠ x in atBot, H x = 0 := by
    have := hc
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
      cocompact_eq_atBot_atTop, EventuallyEq, eventually_sup] at this
    exact this.1
  have hcell (u : ℝ) : quadCell H h u = ∑ s ∈ S, quadJump H s * quadKernel h (s - u) := by
    have h1 : ∫ x in u..u + h, H x =
        ∑ s ∈ S, quadJump H s * ∫ x in u..u + h, quadHinge s x := by
      simp_rw [quad_hinge_expansion hH hz, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_finsetSum fun s _ =>
        ((hinge_cont s).const_mul _).intervalIntegrable _ _
    rw [quadCell, h1, quad_hinge_expansion hH hz u, quad_hinge_expansion hH hz (u + h),
      ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← quad_hinge_cell hh.le, quadCell]; ring
  have h2 := hasSum_cells hH.1 hc hh c
  simp_rw [hcell] at h2
  rw [h2.unique (hasSum_sum fun s _ => (hasSum_kernel hh s c).mul_left (quadJump H s))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [quadKernel, ite_eq_left]
  exact ⟨mul_nonneg hh.le (Int.fract_nonneg _),
    mul_le_of_le_one_right hh.le (Int.fract_lt_one _).le⟩

/-- The absolute trapezoid error is at most `h²/8` times the sum of the upward jumps. Here the
downward jumps have the same total, by `quad_jump_sum`. -/
theorem quad_trapezoid_error {H : ℝ → ℝ} (hH : QuadPL H) (hc : HasCompactSupport H)
    {h : ℝ} (hh : 0 < h) (c : ℝ) :
    |h * ∑' j : ℤ, H (c + j * h) - ∫ x, H x| ≤ h ^ 2 / 8 * quadUp H := by
  obtain ⟨S, hS⟩ := hH
  have hk (s : ℝ) : 0 ≤ h * Int.fract ((s - c) / h) * (h - h * Int.fract ((s - c) / h)) / 2 ∧
      h * Int.fract ((s - c) / h) * (h - h * Int.fract ((s - c) / h)) / 2 ≤ h ^ 2 / 8 := by
    refine ⟨div_nonneg (mul_nonneg (mul_nonneg hh.le (Int.fract_nonneg _)) (sub_nonneg.mpr
      (mul_le_of_le_one_right hh.le (Int.fract_lt_one _).le))) zero_le_two, ?_⟩
    nlinarith [sq_nonneg (h - 2 * (h * Int.fract ((s - c) / h)))]
  have hbal := jump_balance hS hc
  have hup : quadUp H = ∑ s ∈ S, max 0 (quadJump H s) := hS.finsum (g := max 0) (max_self 0)
  rw [quad_trapezoid_signed hS hc hh c, hup, abs_le]
  constructor
  · rw [← hbal, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    nlinarith [mul_le_mul_of_nonneg_left (hk s).2 (le_max_left 0 (-quadJump H s)),
      mul_le_mul_of_nonneg_right (le_max_right 0 (-quadJump H s)) (hk s).1]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    nlinarith [mul_le_mul_of_nonneg_left (hk s).2 (le_max_left 0 (quadJump H s)),
      mul_le_mul_of_nonneg_right (le_max_right 0 (quadJump H s)) (hk s).1]

/-! ### The three grids -/

/-- The weighted grids of indices in Section 9 and their quadrature constants `τ`. -/
inductive QuadGrid : (ℤ → ℝ) → ℝ → Prop
  | full : QuadGrid (fun _ => 1) 1
  | multiples (p : ℕ) (hp : 2 ≤ p) :
      QuadGrid (fun j => if (p : ℤ) ∣ j then (p : ℝ) else 0) ((p : ℝ) ^ 2)
  | nonmultiples (p : ℕ) (hp : 2 ≤ p) :
      QuadGrid (fun j => if (p : ℤ) ∣ j then 0 else (p : ℝ) / ((p : ℝ) - 1))
        ((p : ℝ) * ((p : ℝ) + 1) / ((p : ℝ) - 1))

theorem QuadGrid.pos {w : ℤ → ℝ} {τ : ℝ} (hw : QuadGrid w τ) : 0 < τ := by
  cases hw with
  | full => exact one_pos
  | multiples p hp => positivity
  | nonmultiples p hp =>
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    exact div_pos (by positivity) (by linarith)

/-- Step two with the weights of any of the three grids loses the factor `τ`. -/
theorem quad_grid_error {H : ℝ → ℝ} (hH : QuadPL H) (hc : HasCompactSupport H)
    {w : ℤ → ℝ} {τ : ℝ} (hw : QuadGrid w τ) :
    |2 * ∑' j : ℤ, w j * H (2 * j) - ∫ x, H x| ≤ τ * quadUp H / 2 := by
  have hfull : |2 * ∑' j : ℤ, H (2 * j) - ∫ x, H x| ≤ quadUp H / 2 := by
    have h := quad_trapezoid_error hH hc two_pos 0
    simp only [zero_add, mul_comm _ (2 : ℝ)] at h
    linarith
  have hmult (p : ℕ) (hp : 2 ≤ p) :
      |2 * ∑' j : ℤ, (if (p : ℤ) ∣ j then (p : ℝ) else 0) * H (2 * j) - ∫ x, H x| ≤
        (p : ℝ) ^ 2 * quadUp H / 2 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hinj : Function.Injective fun j : ℤ => (p : ℤ) * j :=
      mul_right_injective₀ (by omega)
    have h1 : ∑' j : ℤ, (if (p : ℤ) ∣ j then (p : ℝ) else 0) * H (2 * j) =
        p * ∑' j : ℤ, H (0 + j * (2 * p)) := by
      rw [← hinj.tsum_eq, ← tsum_mul_left]
      · refine tsum_congr fun j => ?_
        rw [ite_eq_left (dvd_mul_right _ _)]
        push_cast
        congr 2; ring
      · intro j hj
        by_cases h : (p : ℤ) ∣ j
        · obtain ⟨k, rfl⟩ := h
          exact ⟨k, rfl⟩
        · exact absurd (by simp [h]) hj
    have h := quad_trapezoid_error hH hc (h := 2 * p) (by positivity) 0
    rw [h1, show 2 * ((p : ℝ) * ∑' j : ℤ, H (0 + j * (2 * p))) =
      2 * p * ∑' j : ℤ, H (0 + j * (2 * p)) by ring]
    exact h.trans (le_of_eq (by ring))
  cases hw with
  | full => simpa using hfull
  | multiples p hp => exact hmult p hp
  | nonmultiples p hp =>
    have hp1 : (0 : ℝ) < p - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have hs : Summable fun j : ℤ => H (2 * j) := by
      have h := samples_finite hc two_pos 0
      simp only [zero_add, mul_comm _ (2 : ℝ)] at h
      exact summable_of_hasFiniteSupport h
    have hs' : Summable fun j : ℤ => (if (p : ℤ) ∣ j then (p : ℝ) else 0) * H (2 * j) := by
      refine summable_of_hasFiniteSupport ?_
      have := samples_finite hc two_pos 0
      refine this.subset fun j hj => ?_
      simp only [Function.mem_support, zero_add, mul_comm _ (2 : ℝ)] at hj ⊢
      exact right_ne_zero_of_mul hj
    have h1 : ∑' j : ℤ, (if (p : ℤ) ∣ j then 0 else (p : ℝ) / (p - 1)) * H (2 * j) =
        p / (p - 1) * ∑' j : ℤ, H (2 * j) -
          1 / (p - 1) * ∑' j : ℤ, (if (p : ℤ) ∣ j then (p : ℝ) else 0) * H (2 * j) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hs.mul_left _).tsum_sub (hs'.mul_left _)]
      refine tsum_congr fun j => ?_
      split_ifs
      · ring
      · ring
    set A := ∑' j : ℤ, H (2 * j)
    set B := ∑' j : ℤ, (if (p : ℤ) ∣ j then (p : ℝ) else 0) * H (2 * j) with hB
    set I := ∫ x, H x
    have h2 := hmult p hp
    rw [← hB] at h2
    have h3 : 2 * ∑' j : ℤ, (if (p : ℤ) ∣ j then 0 else (p : ℝ) / (p - 1)) * H (2 * j) - I =
        p / (p - 1) * (2 * A - I) - 1 / (p - 1) * (2 * B - I) := by
      rw [h1]; field_simp; ring
    rw [h3]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < p / (p - 1)),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (p - 1))]
    refine (add_le_add (mul_le_mul_of_nonneg_left hfull (by positivity))
      (mul_le_mul_of_nonneg_left h2 (by positivity))).trans (le_of_eq ?_)
    field_simp; ring

/-- Normalized sampling of a row at the positive even integers, with weights `w` on indices. -/
def quadSample (w : ℤ → ℝ) (H : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (x * y)⁻¹ * ∑' j : ℕ, w ((j : ℤ) + 1) * H (2 * ((j : ℝ) + 1))

/-- The normalized error for a function vanishing on the nonpositive axis. -/
theorem quad_sample_error {H : ℝ → ℝ} (hH : QuadPL H) (hc : HasCompactSupport H)
    (h0 : ∀ z ≤ 0, H z = 0) {w : ℤ → ℝ} {τ : ℝ} (hw : QuadGrid w τ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    |quadSample w H x y - (2 * x * y)⁻¹ * ∫ z, H z| ≤ τ * quadUp H / (4 * x * y) := by
  have hinj : Function.Injective fun j : ℕ => (j : ℤ) + 1 := fun a b h => by
    simpa using h
  have h1 : ∑' j : ℕ, w ((j : ℤ) + 1) * H (2 * ((j : ℝ) + 1)) = ∑' j : ℤ, w j * H (2 * j) := by
    rw [← hinj.tsum_eq (f := fun j : ℤ => w j * H (2 * j))]
    · exact tsum_congr fun j => by push_cast; rfl
    · intro j hj
      have h2 : 0 < j := by
        by_contra! h
        have : (j : ℝ) ≤ 0 := by exact_mod_cast h
        exact hj (by simp only [h0 (2 * j) (by linarith), mul_zero])
      exact ⟨(j - 1).toNat, by simp only; omega⟩
  have h2 : quadSample w H x y - (2 * x * y)⁻¹ * ∫ z, H z =
      (2 * x * y)⁻¹ * (2 * ∑' j : ℤ, w j * H (2 * j) - ∫ z, H z) := by
    rw [quadSample, h1]; field_simp
  rw [h2, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (quad_grid_error hH hc hw) (by positivity)).trans
    (le_of_eq ?_)
  field_simp; ring

/-! ### The rows of a profile -/

/-- A profile of Section 3, extended to the line by its endpoint values. -/
structure QuadProfile (F : ℝ → ℝ) (α : ℝ) : Prop where
  pl : QuadPL F
  mono : Monotone F
  zero : ∀ t ≤ 0, F t = 0
  top : ∀ t, 2 ≤ t → F t = α

/-- The ordinary row `H_{F,r}(x,y;z)` of (3). -/
def quadRow (F : ℝ → ℝ) (α r x y z : ℝ) : ℝ :=
  x * max 0 (F ((z + y - x) / x) - max (F ((z - y - x) / x)) (α * (x + y - z) / (r * x)))

/-- The plus row `H_F⁺(x,y;z)`, omitting the linear term in the maximum. -/
def quadPlusRow (F : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  x * max 0 (F ((z + y - x) / x) - F ((z - y - x) / x))

private def scaled (F : ℝ → ℝ) (x c z : ℝ) : ℝ := x * F ((z + c) / x)

private theorem QuadPLOn.mono {H : ℝ → ℝ} {S T : Finset ℝ} (hH : QuadPLOn H S) (h : S ⊆ T) :
    QuadPLOn H T := ⟨hH.1, fun x hx => hH.2 x fun hs => hx (h hs)⟩

private theorem QuadPLOn.sub {f g : ℝ → ℝ} {S : Finset ℝ} (hf : QuadPLOn f S)
    (hg : QuadPLOn g S) : QuadPLOn (fun z => f z - g z) S := by
  refine ⟨hf.1.sub hg.1, fun x hx => ?_⟩
  obtain ⟨m, b, h1⟩ := hf.2 x hx
  obtain ⟨l, d, h2⟩ := hg.2 x hx
  refine ⟨m - l, b - d, ?_⟩
  filter_upwards [h1, h2] with y h3 h4
  rw [h3, h4]; ring

private theorem QuadPLOn.jump_sub {f g : ℝ → ℝ} {S : Finset ℝ} (hf : QuadPLOn f S)
    (hg : QuadPLOn g S) (s : ℝ) :
    quadJump (fun z => f z - g z) s = quadJump f s - quadJump g s := by
  obtain ⟨m, hm⟩ := hf.right s
  obtain ⟨l, hl⟩ := hf.left s
  obtain ⟨m', hm'⟩ := hg.right s
  obtain ⟨l', hl'⟩ := hg.left s
  rw [jump_eq hm hl, jump_eq hm' hl', jump_eq (hm.sub hm') (hl.sub hl')]; ring

private theorem scaled_pl {F : ℝ → ℝ} {S : Finset ℝ} (hF : QuadPLOn F S) {x : ℝ} (hx : 0 < x)
    (c : ℝ) : QuadPLOn (scaled F x c) (S.image fun t => x * t - c) := by
  have hcont : Continuous fun z : ℝ => (z + c) / x := by fun_prop
  refine ⟨continuous_const.mul (hF.1.comp hcont), fun z hz => ?_⟩
  have h1 : (z + c) / x ∉ S := fun h =>
    hz (Finset.mem_image.mpr ⟨_, h, by field_simp; ring⟩)
  obtain ⟨m, b, hmb⟩ := hF.2 _ h1
  refine ⟨m, m * c + x * b, ?_⟩
  filter_upwards [(hcont.tendsto z).eventually hmb] with y hy
  rw [scaled, hy]; field_simp; ring

private theorem scaled_jump {F : ℝ → ℝ} {S : Finset ℝ} (hF : QuadPLOn F S) {x : ℝ}
    (hx : 0 < x) (c z : ℝ) : quadJump (scaled F x c) z = quadJump F ((z + c) / x) := by
  have hcont : Continuous fun z : ℝ => (z + c) / x := by fun_prop
  obtain ⟨m, hm⟩ := hF.right ((z + c) / x)
  obtain ⟨l, hl⟩ := hF.left ((z + c) / x)
  have hr : Tendsto (fun z => (z + c) / x) (𝓝[>] z) (𝓝[>] ((z + c) / x)) :=
    hcont.continuousWithinAt.tendsto_nhdsWithin fun y hy =>
      div_lt_div_of_pos_right (add_lt_add_left (show z < y from hy) c) hx
  have hl' : Tendsto (fun z => (z + c) / x) (𝓝[<] z) (𝓝[<] ((z + c) / x)) :=
    hcont.continuousWithinAt.tendsto_nhdsWithin fun y hy =>
      div_lt_div_of_pos_right (add_lt_add_left (show y < z from hy) c) hx
  have h1 : Slope (Ioi z) (scaled F x c) z m := by
    filter_upwards [hr.eventually hm] with y hy
    rw [scaled, scaled, hy]; field_simp; ring
  have h2 : Slope (Iio z) (scaled F x c) z l := by
    filter_upwards [hl'.eventually hl] with y hy
    rw [scaled, scaled, hy]; field_simp; ring
  rw [jump_eq h1 h2, jump_eq hm hl]

/-- Any jump total is invariant under the rescaling in a row. -/
private theorem scaled_finsum {F : ℝ → ℝ} (hF : QuadPL F) {x : ℝ} (hx : 0 < x) (c : ℝ)
    (g : ℝ → ℝ) : ∑ᶠ z, g (quadJump (scaled F x c) z) = ∑ᶠ t, g (quadJump F t) := by
  obtain ⟨S, hS⟩ := hF
  simp_rw [scaled_jump hS hx c]
  refine finsum_comp (g := fun t => g (quadJump F t)) (fun z => (z + c) / x) ⟨?_, ?_⟩
  · intro a b h
    have : (a + c) / x = (b + c) / x := h
    rw [div_left_inj₀ hx.ne'] at this
    linarith
  · intro t
    exact ⟨x * t - c, by field_simp; ring⟩

private theorem var_split {F : ℝ → ℝ} (hF : QuadPL F) :
    quadUp F + ∑ᶠ s, max 0 (-quadJump F s) = quadVar F := by
  obtain ⟨S, hS⟩ := hF
  rw [quadUp, quadVar, hS.finsum (g := fun v => max 0 v) (by simp),
    hS.finsum (g := fun v => max 0 (-v)) (by simp), hS.finsum (g := fun v => |v|) (by simp),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases le_total 0 (quadJump F s) with h | h
  · rw [max_eq_left (neg_nonpos.mpr h), max_eq_right h, add_zero, abs_of_nonneg h]
  · rw [max_eq_right (neg_nonneg.mpr h), max_eq_left h, zero_add, abs_of_nonpos h]

private theorem scaled_mono {F : ℝ → ℝ} (hF : Monotone F) {x : ℝ} (hx : 0 < x) (c : ℝ) :
    Monotone (scaled F x c) := fun a b h =>
  mul_le_mul_of_nonneg_left (hF (div_le_div_of_nonneg_right (by linarith) hx.le)) hx.le

private theorem QuadProfile.scaled_zero {F : ℝ → ℝ} {α : ℝ} (hF : QuadProfile F α) {x c z : ℝ}
    (hx : 0 < x) (h : z + c ≤ 0) : scaled F x c z = 0 := by
  rw [scaled, hF.zero _ (div_nonpos_of_nonpos_of_nonneg h hx.le), mul_zero]

private theorem QuadProfile.scaled_top {F : ℝ → ℝ} {α : ℝ} (hF : QuadProfile F α) {x c z : ℝ}
    (hx : 0 < x) (h : 2 * x ≤ z + c) : scaled F x c z = x * α := by
  rw [scaled, hF.top _ ((le_div_iff₀ hx).mpr h)]

theorem QuadProfile.nonneg {F : ℝ → ℝ} {α : ℝ} (hF : QuadProfile F α) : 0 ≤ α := by
  rw [← hF.zero 0 le_rfl, ← hF.top 2 le_rfl]
  exact hF.mono zero_le_two

private theorem plus_eq {F : ℝ → ℝ} (hF : Monotone F) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    quadPlusRow F x y = fun z => scaled F x (y - x) z - scaled F x (-y - x) z := by
  funext z
  have h : F ((z - y - x) / x) ≤ F ((z + y - x) / x) :=
    hF (div_le_div_of_nonneg_right (by linarith) hx.le)
  rw [quadPlusRow, max_eq_right (sub_nonneg.mpr h), scaled, scaled, ← add_sub_assoc,
    show z + (-y - x) = z - y - x by ring]
  ring

/-- The plus row is piecewise linear with compact support, and its upward jumps total at most
`V_F`. Its derivative is the difference of two translated copies of a rescaled `F'`. -/
theorem quad_plus_row {F : ℝ → ℝ} {α : ℝ} (hF : QuadProfile F α) {x y : ℝ} (hx : 0 < x)
    (hy : 0 ≤ y) : QuadPL (quadPlusRow F x y) ∧ HasCompactSupport (quadPlusRow F x y) ∧
      quadUp (quadPlusRow F x y) ≤ quadVar F := by
  obtain ⟨S, hS⟩ := hF.pl
  have h1 := (scaled_pl hS hx (y - x)).mono
    (Finset.subset_union_left (s₂ := S.image fun t => x * t - (-y - x)))
  have h2 := (scaled_pl hS hx (-y - x)).mono
    (Finset.subset_union_right (s₁ := S.image fun t => x * t - (y - x)))
  rw [plus_eq hF.mono hx hy]
  refine ⟨⟨_, h1.sub h2⟩, ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := x - y)
      (b := 3 * x + y)) fun z hz => ?_
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · exact hz (by simp only; rw [hF.scaled_zero hx (by linarith),
        hF.scaled_zero hx (by linarith), sub_self])
    · exact hz (by simp only; rw [hF.scaled_top hx (by linarith),
        hF.scaled_top hx (by linarith), sub_self])
  · rw [← var_split hF.pl, quadUp, (h1.sub h2).finsum (g := fun v => max 0 v) (by simp), quadUp,
      ← scaled_finsum hF.pl hx (y - x) (fun v => max 0 v),
      ← scaled_finsum hF.pl hx (-y - x) (fun v => max 0 (-v)),
      h1.finsum (g := fun v => max 0 v) (by simp), h2.finsum (g := fun v => max 0 (-v)) (by simp),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [h1.jump_sub h2]
    refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
    linarith [le_max_right 0 (quadJump (scaled F x (y - x)) s),
      le_max_right 0 (-quadJump (scaled F x (-y - x)) s)]

/-- The three pieces of an ordinary row. The positive part becomes active at `z₀` and the two
lower terms switch at `x + y`. -/
private theorem row_pieces {F : ℝ → ℝ} {α r x y : ℝ} (hF : QuadProfile F α) (hr : 0 < r)
    (hx : 0 < x) (hy : 0 < y) : ∃ z₀, x - y ≤ z₀ ∧ z₀ ≤ x + y ∧
      (∀ z ≤ z₀, quadRow F α r x y z = 0) ∧
      (∀ z, z₀ ≤ z → z ≤ x + y →
        quadRow F α r x y z = scaled F x (y - x) z - α / r * (x + y - z)) ∧
      ∀ z, x + y ≤ z →
        quadRow F α r x y z = scaled F x (y - x) z - scaled F x (-y - x) z := by
  have hα := hF.nonneg
  have har : 0 ≤ α / r := div_nonneg hα hr.le
  have hrow (z : ℝ) : quadRow F α r x y z =
      max 0 (scaled F x (y - x) z - max (scaled F x (-y - x) z) (α / r * (x + y - z))) := by
    rw [quadRow, mul_max_of_nonneg _ _ hx.le, mul_zero, mul_sub, mul_max_of_nonneg _ _ hx.le,
      scaled, scaled, ← add_sub_assoc, show z + (-y - x) = z - y - x by ring]
    congr 3
    field_simp
  have hm1 := scaled_mono hF.mono hx (y - x)
  have hm2 := scaled_mono hF.mono hx (-y - x)
  have hlow (z : ℝ) (hz : z ≤ x + y) : quadRow F α r x y z =
      max 0 (scaled F x (y - x) z - α / r * (x + y - z)) := by
    rw [hrow, hF.scaled_zero (c := -y - x) hx (by linarith),
      max_eq_right (mul_nonneg har (by linarith))]
  have hcont : Continuous fun z => scaled F x (y - x) z - α / r * (x + y - z) := by
    obtain ⟨S, hS⟩ := hF.pl
    exact (scaled_pl hS hx (y - x)).1.sub (by fun_prop)
  obtain ⟨z₀, hz, h0⟩ := intermediate_value_Icc (show x - y ≤ x + y by linarith)
    hcont.continuousOn (show (0 : ℝ) ∈ Icc _ _ by
      constructor
      · rw [hF.scaled_zero hx (by linarith)]
        linarith [mul_nonneg har (show 0 ≤ x + y - (x - y) by linarith)]
      · have h := hm1 (show x - y ≤ x + y by linarith)
        rw [hF.scaled_zero hx (by linarith)] at h
        rw [sub_self, mul_zero, sub_zero]
        exact h)
  simp only at h0
  refine ⟨z₀, hz.1, hz.2, fun z h => ?_, fun z h h' => ?_, fun z h => ?_⟩
  · rw [hlow z (h.trans hz.2), max_eq_left]
    linarith [hm1 h, mul_le_mul_of_nonneg_left (sub_le_sub_left h (x + y)) har]
  · rw [hlow z h', max_eq_right]
    linarith [hm1 h, mul_le_mul_of_nonneg_left (sub_le_sub_left h (x + y)) har]
  · have h1 : 0 ≤ scaled F x (-y - x) z := by
      rw [scaled]
      refine mul_nonneg hx.le ?_
      rw [← hF.zero 0 le_rfl]
      exact hF.mono (div_nonneg (by linarith) hx.le)
    have h2 : scaled F x (-y - x) z ≤ scaled F x (y - x) z :=
      mul_le_mul_of_nonneg_left (hF.mono (div_le_div_of_nonneg_right (by linarith) hx.le)) hx.le
    rw [hrow, max_eq_left (a := scaled F x (-y - x) z)
      ((mul_nonpos_of_nonneg_of_nonpos har (by linarith)).trans h1),
      max_eq_right (sub_nonneg.mpr h2)]

private theorem slope_line (A : Set ℝ) (k d z : ℝ) : Slope A (fun t => k * (d - t)) z (-k) :=
  Eventually.of_forall fun t => by ring

/-- An ordinary or rightward row is piecewise linear with compact support, and its upward jumps
total at most `V_F + α/r`. The slope may change exactly at the switch, and the activation may
coincide with it. -/
theorem quad_ordinary_row {F : ℝ → ℝ} {α r x y : ℝ} (hF : QuadProfile F α) (hr : 0 < r)
    (hx : 0 < x) (hy : 0 < y) : QuadPL (quadRow F α r x y) ∧
      HasCompactSupport (quadRow F α r x y) ∧
      quadUp (quadRow F α r x y) ≤ quadVar F + α / r := by
  have har : 0 ≤ α / r := div_nonneg hF.nonneg hr.le
  obtain ⟨z₀, hz1, hz2, hA, hB, hC⟩ := row_pieces hF hr hx hy
  obtain ⟨S, hS⟩ := hF.pl
  set G := scaled F x (y - x) with hG
  set K := scaled F x (-y - x) with hK
  set R := quadRow F α r x y with hR
  let T : Finset ℝ := (S.image fun t => x * t - (y - x)) ∪
    (S.image fun t => x * t - (-y - x)) ∪ {z₀, x + y}
  have h1 : QuadPLOn G T := (scaled_pl hS hx (y - x)).mono
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have h2 : QuadPLOn K T := (scaled_pl hS hx (-y - x)).mono
    (Finset.subset_union_right.trans Finset.subset_union_left)
  have hzT : z₀ ∈ T := Finset.mem_union_right _ (by simp)
  have hsT : x + y ∈ T := Finset.mem_union_right _ (by simp)
  have hcont : Continuous R := by
    have := hS.1
    rw [hR]
    unfold quadRow
    fun_prop
  have hPL : QuadPLOn R T := by
    refine ⟨hcont, fun z hz => ?_⟩
    obtain ⟨m, b, hm⟩ := h1.2 z hz
    obtain ⟨l, d, hl⟩ := h2.2 z hz
    have hne1 : z ≠ z₀ := fun h => hz (h ▸ hzT)
    have hne2 : z ≠ x + y := fun h => hz (h ▸ hsT)
    rcases lt_or_gt_of_ne hne1 with h | h
    · refine ⟨0, 0, ?_⟩
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [hA t (le_of_lt ht)]; ring
    · rcases lt_or_gt_of_ne hne2 with h' | h'
      · refine ⟨m + α / r, b - α / r * (x + y), ?_⟩
        filter_upwards [Ioi_mem_nhds h, Iio_mem_nhds h', hm] with t ht ht' hmt
        rw [hB t (le_of_lt ht) (le_of_lt ht'), hmt]; ring
      · refine ⟨m - l, b - d, ?_⟩
        filter_upwards [Ioi_mem_nhds h', hm, hl] with t ht hmt hlt
        rw [hC t (le_of_lt ht), hmt, hlt]; ring
  refine ⟨⟨T, hPL⟩, ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := x - y)
      (b := 3 * x + y)) fun z hz => ?_
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · exact hz (hA z (by linarith))
    · refine hz ?_
      rw [hC z (by linarith), hG, hK, hF.scaled_top hx (by linarith),
        hF.scaled_top hx (by linarith), sub_self]
  -- The three kinds of jump locations, bounding each upward jump of the row.
  let u := fun s => max 0 (quadJump G s)
  let d := fun s => max 0 (-quadJump K s)
  have hu (s : ℝ) : 0 ≤ u s := le_max_left _ _
  have hd (s : ℝ) : 0 ≤ d s := le_max_left _ _
  have hbelow (s : ℝ) (hs : s ≤ z₀) : Slope (Iio s) R s 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : t < s := ht
    rw [hA t (by linarith), hA s hs]; ring
  have hmid (s m : ℝ) (h : z₀ ≤ s) (h' : s < x + y) (hm : Slope (Ioi s) G s m) :
      Slope (Ioi s) R s (m + α / r) := by
    rw [← sub_neg_eq_add]
    refine (hm.sub (slope_line _ (α / r) (x + y) s)).congr ?_ (hB s h h'.le)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h')] with t ht ht'
    exact hB t (h.trans (le_of_lt ht)) (le_of_lt ht')
  have hmid' (s m : ℝ) (h : z₀ < s) (h' : s ≤ x + y) (hm : Slope (Iio s) G s m) :
      Slope (Iio s) R s (m + α / r) := by
    rw [← sub_neg_eq_add]
    refine (hm.sub (slope_line _ (α / r) (x + y) s)).congr ?_ (hB s h.le h')
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h)] with t ht ht'
    exact hB t (le_of_lt ht') ((le_of_lt ht).trans h')
  have hend (s m l : ℝ) (h : x + y ≤ s) (hm : Slope (Ioi s) G s m) (hl : Slope (Ioi s) K s l) :
      Slope (Ioi s) R s (m - l) := by
    refine (hm.sub hl).congr ?_ (hC s h)
    filter_upwards [self_mem_nhdsWithin] with t ht using hC t (h.trans (le_of_lt ht))
  have hend' (s m l : ℝ) (h : x + y < s) (hm : Slope (Iio s) G s m)
      (hl : Slope (Iio s) K s l) : Slope (Iio s) R s (m - l) := by
    refine (hm.sub hl).congr ?_ (hC s h.le)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with t ht using hC t (le_of_lt ht)
  have hKm : Monotone K := scaled_mono hF.mono hx _
  -- Below the activation there is no jump.
  have hj1 (s : ℝ) (hs : s < z₀) : max 0 (quadJump R s) = 0 := by
    have h : Slope (Ioi s) R s 0 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs)] with t ht
      have ht : t < z₀ := ht
      rw [hA t ht.le, hA s hs.le]; ring
    rw [jump_eq h (hbelow s hs.le), sub_self, max_self]
  -- The activation costs `α/r` and the upward jumps of the first slope so far.
  have hj2 : max 0 (quadJump R z₀) ≤ α / r + ∑ s ∈ T with s ≤ z₀, u s := by
    obtain ⟨m, hm⟩ := h1.right z₀
    obtain ⟨l, hl⟩ := h2.right z₀
    have hz : ∀ᶠ z in atBot, G z = 0 := by
      filter_upwards [eventually_le_atBot (x - y)] with z hz
      exact hF.scaled_zero hx (by linarith)
    have hle : m ≤ ∑ s ∈ T with s ≤ z₀, u s := by
      rw [right_slope_eq h1 hz hm]
      exact Finset.sum_le_sum fun s _ => le_max_right _ _
    refine max_le (add_nonneg har (Finset.sum_nonneg fun s _ => hu s)) ?_
    rcases hz2.lt_or_eq with h | h
    · rw [jump_eq (hmid z₀ m le_rfl h hm) (hbelow z₀ le_rfl)]; linarith
    · rw [jump_eq (hend z₀ m l h.ge hm hl) (hbelow z₀ le_rfl)]
      linarith [hl.nonneg hKm]
  -- Afterwards only upward jumps of the first slope and downward jumps of the second count.
  have hj3 (s : ℝ) (hs : z₀ < s) : max 0 (quadJump R s) ≤ u s + d s := by
    obtain ⟨m, hm⟩ := h1.right s
    obtain ⟨m', hm'⟩ := h1.left s
    obtain ⟨l, hl⟩ := h2.right s
    obtain ⟨l', hl'⟩ := h2.left s
    have hus : m - m' ≤ u s := jump_eq hm hm' ▸ le_max_right 0 (quadJump G s)
    have hds : -(l - l') ≤ d s := jump_eq hl hl' ▸ le_max_right 0 (-quadJump K s)
    refine max_le (add_nonneg (hu s) (hd s)) ?_
    rcases lt_trichotomy s (x + y) with h | h | h
    · rw [jump_eq (hmid s m hs.le h hm) (hmid' s m' hs h.le hm')]
      linarith [hd s]
    · rw [jump_eq (hend s m l h.ge hm hl) (hmid' s m' hs h.le hm')]
      linarith [hd s, hl.nonneg hKm]
    · rw [jump_eq (hend s m l h.le hm hl) (hend' s m' l' h hm' hl')]
      linarith
  have hsplit (g : ℝ → ℝ) : ∑ s ∈ T, g s = ∑ s ∈ T with s ≤ z₀, g s + ∑ s ∈ T with ¬ s ≤ z₀, g s :=
    (Finset.sum_filter_add_sum_filter_not T (· ≤ z₀) g).symm
  have hlow : ∑ s ∈ T with s ≤ z₀, max 0 (quadJump R s) = max 0 (quadJump R z₀) := by
    refine Finset.sum_eq_single z₀ (fun s hs hne => ?_) fun h => ?_
    · exact hj1 s (lt_of_le_of_ne (Finset.mem_filter.mp hs).2 hne)
    · exact absurd (by simp [hzT]) h
  have hhigh : ∑ s ∈ T with ¬ s ≤ z₀, max 0 (quadJump R s) ≤
      ∑ s ∈ T with ¬ s ≤ z₀, u s + ∑ s ∈ T, d s := by
    refine (Finset.sum_le_sum fun s hs => hj3 s (not_le.mp (Finset.mem_filter.mp hs).2)).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add le_rfl
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => hd s)
  have hvar : quadVar F = ∑ s ∈ T, u s + ∑ s ∈ T, d s := by
    rw [← var_split hF.pl, quadUp, ← scaled_finsum hF.pl hx (y - x) (fun v => max 0 v),
      ← scaled_finsum hF.pl hx (-y - x) (fun v => max 0 (-v)),
      h1.finsum (g := fun v => max 0 v) (by simp), h2.finsum (g := fun v => max 0 (-v)) (by simp)]
  rw [quadUp, hPL.finsum (g := fun v => max 0 v) (by simp), hsplit, hlow, hvar, hsplit u]
  linarith

/-! ### Display (37) -/

/-- Sampled arguments of an ordinary row vanish on the nonpositive axis when `r ≤ 2`. -/
theorem quad_row_zero {F : ℝ → ℝ} {α r x y : ℝ} (hF : QuadProfile F α) (hr : 0 < r)
    (hr2 : r ≤ 2) (hx : 0 < x) (hy : 0 < y) (z : ℝ) (hz : z ≤ 0) :
    quadRow F α r x y z = 0 := by
  have hα := hF.nonneg
  have h : F ((z + y - x) / x) ≤ α * (x + y - z) / (r * x) := by
    rcases le_total y x with h | h
    · rw [hF.zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hx.le)]
      exact div_nonneg (mul_nonneg hα (by linarith)) (by positivity)
    · have h1 : F ((z + y - x) / x) ≤ α := by
        rw [← hF.top _ (le_max_left 2 ((z + y - x) / x))]
        exact hF.mono (le_max_right _ _)
      refine h1.trans ((le_div_iff₀ (by positivity)).mpr ?_)
      exact mul_le_mul_of_nonneg_left (by nlinarith) hα
  have h1 := h.trans (le_max_right (F ((z - y - x) / x)) _)
  rw [quadRow, max_eq_left (sub_nonpos.mpr h1), mul_zero]

/-- A plus row with `y ≤ x` vanishes on the nonpositive axis. -/
theorem quad_plus_row_zero {F : ℝ → ℝ} {α x y : ℝ} (hF : QuadProfile F α) (hx : 0 < x)
    (hy : 0 ≤ y) (hyx : y ≤ x) (z : ℝ) (hz : z ≤ 0) : quadPlusRow F x y z = 0 := by
  rw [quadPlusRow, hF.zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hx.le),
    hF.zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hx.le), sub_self, max_self, mul_zero]

/-- Display (37) for an ordinary (`r = 1`) or rightward (`r = 2`) row, in either orientation and
for each of the three grids. The bound is two-sided. -/
theorem quad_error_row {F : ℝ → ℝ} {α r x y : ℝ} (hF : QuadProfile F α) (hr : 0 < r)
    (hr2 : r ≤ 2) (hx : 0 < x) (hy : 0 < y) {w : ℤ → ℝ} {τ : ℝ} (hw : QuadGrid w τ) :
    |quadSample w (quadRow F α r x y) x y - (2 * x * y)⁻¹ * ∫ z, quadRow F α r x y z| ≤
      τ * (quadVar F + α / r) / (4 * x * y) := by
  obtain ⟨h1, h2, h3⟩ := quad_ordinary_row hF hr hx hy
  refine (quad_sample_error h1 h2 (quad_row_zero hF hr hr2 hx hy) hw hx hy).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hw.pos.le) (by positivity)

/-- The reverse plus row of (37), with primary length `y` and partner length `x ≤ y`. The term
`α/r` is dropped. -/
theorem quad_error_plus {F : ℝ → ℝ} {α x y : ℝ} (hF : QuadProfile F α) (hx : 0 < x)
    (hxy : x ≤ y) {w : ℤ → ℝ} {τ : ℝ} (hw : QuadGrid w τ) :
    |quadSample w (quadPlusRow F y x) y x - (2 * y * x)⁻¹ * ∫ z, quadPlusRow F y x z| ≤
      τ * quadVar F / (4 * y * x) := by
  have hy : 0 < y := hx.trans_le hxy
  obtain ⟨h1, h2, h3⟩ := quad_plus_row hF hy hx.le
  refine (quad_sample_error h1 h2 (quad_plus_row_zero hF hy hx.le hxy) hw hy hx).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hw.pos.le) (by positivity)

end LonelyRunner.Gain55
