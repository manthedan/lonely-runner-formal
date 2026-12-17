module

public import Gain55.Kernels

@[expose] public section

/-!
Facts about the profiles given by tables, as used in §§3 and 9. The interpolation is a
combination of hinges at the knots 2i/k, so its slope jumps can be read off the table.
-/

open Finset MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55

/-- The knot 2i/k. -/
def tableKnot (a : List ℕ) (i : ℕ) : ℝ := 2*i/tablePieces a

/-- The slope on piece i. -/
def tableSlope (a : List ℕ) (i : ℕ) : ℝ := tableStep a i * tablePieces a/2

/-- The slope jump at knot i, with zero slopes outside [0,2]. -/
def tableJump (a : List ℕ) (i : ℕ) : ℝ :=
  (if i < tablePieces a then tableSlope a i else 0) - if 0 < i then tableSlope a (i-1) else 0

variable {a : List ℕ}

private theorem clamp_hinge (u : ℝ) : max 0 (min 1 u) = max 0 u - max 0 (u-1) := by
  rcases le_total u 0 with h|h
  · rw [min_eq_right (by linarith), max_eq_left h, max_eq_left (by linarith)]; ring
  rcases le_total u 1 with h'|h'
  · rw [min_eq_right h', max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [min_eq_left h', max_eq_right h, max_eq_right zero_le_one, max_eq_right (by linarith)]; ring

private theorem table_pos (h : 0 < tablePieces a) : (0:ℝ) < tablePieces a := by exact_mod_cast h

/-- One ramp is the difference of the hinges at its end knots. -/
private theorem ramp_hinge (h : 0 < tablePieces a) (i : ℕ) (t : ℝ) :
    tableStep a i * max 0 (min 1 (tablePieces a*t/2 - i)) =
      tableSlope a i * quadHinge (tableKnot a i) t -
        tableSlope a i * quadHinge (tableKnot a (i+1)) t := by
  have hk := table_pos h
  have e (c : ℝ) : max 0 (tablePieces a*t/2 - c) = tablePieces a/2 * max 0 (t - 2*c/tablePieces a) := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
    congr 1
    field_simp
  rw [clamp_hinge, sub_sub, e, e]
  unfold tableSlope quadHinge tableKnot
  push_cast
  ring

theorem tableProfile_hinge (h : 0 < tablePieces a) (t : ℝ) :
    tableProfile a t = ∑ i ∈ range (tablePieces a + 1), tableJump a i * quadHinge (tableKnot a i) t := by
  unfold tableProfile tableJump
  simp_rw [ramp_hinge h, sub_mul, sum_sub_distrib]
  congr 1
  · rw [sum_range_succ, ite_eq_right (lt_irrefl _), zero_mul, add_zero]
    exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.mp hi)]
  · rw [sum_range_succ']
    simp

private theorem clamp_mono {u v : ℝ} (h : u ≤ v) : max 0 (min 1 u) ≤ max 0 (min 1 v) :=
  max_le_max le_rfl (min_le_min le_rfl h)

/-- The ramps add up to a single ramp of length k. -/
private theorem clamp_sum (m : ℕ) (u : ℝ) :
    ∑ i ∈ range m, max 0 (min 1 (u - i)) = max 0 (min (m:ℝ) u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    rw [sum_range_succ, ih]
    push_cast
    rcases le_total u m with h|h
    · rw [min_eq_right h, min_eq_right (by linarith : u ≤ m+1),
        min_eq_right (by linarith : u-m ≤ 1), max_eq_left (by linarith : u-m ≤ 0), add_zero]
    rcases le_total u (m+1) with h'|h'
    · rw [min_eq_left h, min_eq_right h', min_eq_right (by linarith : u-m ≤ 1),
        max_eq_right (by linarith : 0 ≤ u-m), max_eq_right hm, max_eq_right (by linarith)]
      ring
    · rw [min_eq_left h, min_eq_left h', min_eq_left (by linarith : 1 ≤ u-m),
        max_eq_right hm, max_eq_right zero_le_one, max_eq_right (by linarith)]

theorem tableProfile_mono (h : TableValid a) : Monotone (tableProfile a) := by
  intro s t hst
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (clamp_mono ?_)
    (tableStep_nonneg h (mem_range.mp hi))
  gcongr

theorem tableProfile_zero {t : ℝ} (ht : t ≤ 0) : tableProfile a t = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have h₁ : tablePieces a * t/2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ht) zero_le_two
  rw [max_eq_left, mul_zero]
  exact (min_le_right _ _).trans (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])

/-- The value at a knot is the table entry. -/
theorem tableProfile_knot (h : TableValid a) {m : ℕ} (hm : m ≤ tablePieces a) :
    tableProfile a (tableKnot a m) = (a.getD m 0 : ℝ)/1000000 := by
  have hk := table_pos h.1
  rw [← tableStep_sum h.2.1, tableProfile, ← sum_subset (range_subset_range.mpr hm)]
  · refine sum_congr rfl fun i hi => ?_
    have : (i:ℝ) + 1 ≤ m := by exact_mod_cast mem_range.mp hi
    rw [tableKnot, show (tablePieces a:ℝ)*(2*m/tablePieces a)/2 = m by field_simp,
      min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · intro i _ hi
    have : (m:ℝ) ≤ i := by exact_mod_cast not_lt.mp (mem_range.not.mp hi)
    rw [tableKnot, show (tablePieces a:ℝ)*(2*m/tablePieces a)/2 = m by field_simp,
      max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem tableProfile_top (h : TableValid a) {t : ℝ} (ht : 2 ≤ t) :
    tableProfile a t = tableMass a := by
  have hk := table_pos h.1
  rw [tableMass, ← tableStep_sum h.2.1, tableProfile]
  refine sum_congr rfl fun i hi => ?_
  have h₁ : (i:ℝ) + 1 ≤ tablePieces a := by exact_mod_cast mem_range.mp hi
  have h₂ : (tablePieces a:ℝ)*2 ≤ tablePieces a * t := mul_le_mul_of_nonneg_left ht hk.le
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]

private theorem hinge_pl (S : Finset ℝ) {s : ℝ} (hs : s ∈ S) (c : ℝ) :
    QuadPLOn (fun t => c * quadHinge s t) S := by
  refine ⟨by unfold quadHinge; fun_prop, fun x hx => ?_⟩
  rcases lt_or_gt_of_ne (fun h : x = s => hx (h ▸ hs)) with h|h
  · refine ⟨0, 0, ?_⟩
    filter_upwards [gt_mem_nhds h] with y hy
    rw [quadHinge, max_eq_left (by linarith)]; ring
  · refine ⟨c, -c*s, ?_⟩
    filter_upwards [lt_mem_nhds h] with y hy
    rw [quadHinge, max_eq_right (by linarith)]; ring

private theorem sum_pl {ι : Type*} (S : Finset ℝ) (I : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ I, QuadPLOn (f i) S) : QuadPLOn (fun t => ∑ i ∈ I, f i t) S := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨by simpa using continuous_const, fun _ _ => ⟨0, 0, by simp⟩⟩
  | insert i I hi ih =>
    obtain ⟨h₁, h₂⟩ := h i (mem_insert_self _ _)
    obtain ⟨h₃, h₄⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    simp_rw [sum_insert hi]
    refine ⟨h₁.add h₃, fun x hx => ?_⟩
    obtain ⟨m, b, hm⟩ := h₂ x hx
    obtain ⟨m', b', hm'⟩ := h₄ x hx
    refine ⟨m+m', b+b', ?_⟩
    filter_upwards [hm, hm'] with y hy hy'
    rw [hy, hy']; ring

/-- A valid table gives a profile in the sense of (37). -/
theorem tableProfile_quad (h : TableValid a) : QuadProfile (tableProfile a) (tableMass a) := by
  refine ⟨⟨(range (tablePieces a + 1)).image (tableKnot a), ?_⟩, tableProfile_mono h,
    fun _ => tableProfile_zero, fun _ => tableProfile_top h⟩
  rw [show tableProfile a = _ from funext (tableProfile_hinge h.1)]
  exact sum_pl _ _ fun i hi => hinge_pl _ (mem_image_of_mem _ hi) _

/-- A valid table gives a profile in the sense of (4). -/
theorem tableProfile_pairing (h : TableValid a) :
    PairingProfile (tableProfile a) (tableMass a) := (tableProfile_quad h).pairing (tableMass_pos h)

/-- A Lipschitz constant from the largest increment. -/
theorem tableProfile_lipschitz (h : TableValid a) {L : ℝ} (hL : ∀ i < tablePieces a,
    tableSlope a i ≤ L) (s t : ℝ) : |tableProfile a s - tableProfile a t| ≤ L*|s-t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact this t s (le_of_not_ge hst)
  have hk := table_pos h.1
  have hL0 : 0 ≤ L := le_trans
    (div_nonneg (mul_nonneg (tableStep_nonneg h h.1) hk.le) zero_le_two) (hL 0 h.1)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (tableProfile_mono h hst)), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hst)]
  let c (u : ℝ) (i : ℕ) := max 0 (min 1 (tablePieces a*u/2 - i))
  have hs : tableProfile a t - tableProfile a s ≤
      2*L/tablePieces a * ∑ i ∈ range (tablePieces a), (c t i - c s i) := by
    rw [tableProfile, tableProfile, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (clamp_mono (by gcongr)))
    have := hL i (mem_range.mp hi)
    rw [tableSlope] at this
    rw [le_div_iff₀ hk]; linarith
  refine hs.trans ?_
  rw [sum_sub_distrib, clamp_sum, clamp_sum]
  have hd : max 0 (min (tablePieces a:ℝ) (tablePieces a*t/2)) -
      max 0 (min (tablePieces a:ℝ) (tablePieces a*s/2)) ≤ tablePieces a*(t-s)/2 := by
    have hst' : tablePieces a*s/2 ≤ tablePieces a*t/2 := by gcongr
    rcases le_total (tablePieces a*t/2) (tablePieces a:ℝ) with h₁|h₁ <;>
    rcases le_total (tablePieces a*s/2) (tablePieces a:ℝ) with h₂|h₂ <;>
    rcases le_total 0 (tablePieces a*t/2) with h₃|h₃ <;>
    rcases le_total 0 (tablePieces a*s/2) with h₄|h₄ <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hk.le, *] <;> linarith
  calc _ ≤ 2*L/tablePieces a * (tablePieces a*(t-s)/2) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by field_simp

/-! ### The variation and the integral -/

private theorem hinge_hasDeriv (s x : ℝ) :
    HasDerivWithinAt (quadHinge s) (if s ≤ x then 1 else 0) (Set.Ioi x) x ∧
    HasDerivWithinAt (quadHinge s) (if s < x then 1 else 0) (Set.Iio x) x := by
  have lin (A : Set ℝ) : HasDerivWithinAt (fun y => y - s) 1 A x :=
    ((hasDerivAt_id x).sub_const s).hasDerivWithinAt
  have zero (A : Set ℝ) : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) 0 A x := hasDerivWithinAt_const _ _ _
  have eqlin {y : ℝ} (h : s ≤ y) : quadHinge s y = y - s := max_eq_right (by linarith)
  have eqz {y : ℝ} (h : y ≤ s) : quadHinge s y = 0 := max_eq_left (by linarith)
  constructor
  · split_ifs with h
    · exact (lin _).congr (fun y hy => eqlin (h.trans (le_of_lt hy))) (eqlin h)
    · have h := not_le.mp h
      refine (zero _).congr_of_eventuallyEq ?_ (eqz h.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with y hy using eqz (le_of_lt hy)
  · split_ifs with h
    · refine (lin _).congr_of_eventuallyEq ?_ (eqlin h.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with y hy using eqlin (le_of_lt hy)
    · exact (zero _).congr (fun y hy => eqz ((le_of_lt hy).trans (not_lt.mp h))) (eqz (not_lt.mp h))

/-- The derivative of a finite hinge combination jumps by the coefficients at each point. -/
theorem quadJump_hinges {ι : Type*} (I : Finset ι) (c s : ι → ℝ) (x : ℝ) :
    quadJump (fun t => ∑ i ∈ I, c i * quadHinge (s i) t) x = ∑ i ∈ I, if s i = x then c i else 0 := by
  have hr := HasDerivWithinAt.fun_sum (u := I) (A := fun i t => c i * quadHinge (s i) t)
    fun i _ => ((hinge_hasDeriv (s i) x).1.const_mul (c i))
  have hl := HasDerivWithinAt.fun_sum (u := I) (A := fun i t => c i * quadHinge (s i) t)
    fun i _ => ((hinge_hasDeriv (s i) x).2.const_mul (c i))
  rw [quadJump, hr.derivWithin (uniqueDiffWithinAt_Ioi x), hl.derivWithin (uniqueDiffWithinAt_Iio x),
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (s i) x with h|h|h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']

private theorem tableKnot_inj (h : 0 < tablePieces a) : Function.Injective (tableKnot a) := by
  intro i j hij
  have hk := table_pos h
  unfold tableKnot at hij
  have : (i:ℝ) = j := by field_simp at hij; linarith
  exact_mod_cast this

/-- The total variation of the slope is the sum of the absolute jumps of the table. -/
theorem tableProfile_var (h : 0 < tablePieces a) :
    quadVar (tableProfile a) = ∑ i ∈ range (tablePieces a + 1), |tableJump a i| := by
  have hj (x : ℝ) : quadJump (tableProfile a) x =
      ∑ i ∈ range (tablePieces a + 1), if tableKnot a i = x then tableJump a i else 0 := by
    rw [show tableProfile a = _ from funext (tableProfile_hinge h), quadJump_hinges]
  unfold quadVar
  rw [finsum_eq_sum_of_support_subset (s := (range (tablePieces a + 1)).image (tableKnot a)),
    sum_image (tableKnot_inj h).injOn]
  · refine sum_congr rfl fun i hi => ?_
    rw [hj]
    simp only [(tableKnot_inj h).eq_iff, sum_ite_eq', hi, ↓reduceIte]
  · intro x hx
    rw [Function.mem_support, abs_ne_zero, hj] at hx
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hx
    rw [coe_image]
    refine ⟨i, mem_coe.mpr hi, ?_⟩
    by_contra hc
    exact hne (ite_eq_right hc)

end LonelyRunner.Gain55
