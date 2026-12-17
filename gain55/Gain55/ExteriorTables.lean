module

public import Gain55.ProfileTables
public import Gain55.ExteriorRows
public import Gain55.ExteriorShift

@[expose] public section

/-!
The unbounded part of §9 as a finite check on rational numbers.

A row is a list of components, each a table and one of the three grids. Every knot t_i gives
the bound (α - F(t_i)) + (x/y) m_i for the normalized integral of a component, with
m_i the moment below the knot. For a sum of two rows the bounds at two fixed knots add up to
c + w s + w'/s, which is convex in the ratio s = x/y. Hence two evaluations settle a whole
interval of ratios, and at most four intervals are needed in any test.
-/

open Finset MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55

/-! ### Rational data of a table -/

/-- The ordinate at knot i. -/
def extVal (a : List ℕ) (i : ℕ) : ℚ := (a.getD i 0 : ℚ)/1000000

/-- The mass of a table. -/
def extMass (a : List ℕ) : ℚ := extVal a (tablePieces a)

/-- t F(t) - ∫ F over [0,t] at the knot t = 2i/k, as a sum over pieces. -/
def extArea (a : List ℕ) (i : ℕ) : ℚ :=
  ∑ j ∈ range i, (extVal a (j+1) - extVal a j) * (2*j+1)/tablePieces a

/-- The moment of T_* below knot i. -/
def extMom (a : List ℕ) (r : ℚ) (i : ℕ) : ℚ :=
  (extArea a i + r * extVal a i^2/(2*extMass a))/2

/-- The slope on piece i. -/
def extSlope (a : List ℕ) (i : ℕ) : ℚ := (extVal a (i+1) - extVal a i) * tablePieces a/2

/-- The variation V_F of the slopes, with zero slopes outside [0,2]. -/
def extVar (a : List ℕ) : ℚ := ∑ i ∈ range (tablePieces a + 1),
  |(if i < tablePieces a then extSlope a i else 0) - if 0 < i then extSlope a (i-1) else 0|

/-- The number of pieces on which the ratio s times the mean of T_* is at most one. -/
def extKnot (a : List ℕ) (r s : ℚ) : ℕ :=
  ((List.range (tablePieces a)).filter fun i =>
    s * ((2*i+1)/tablePieces a + r * (extVal a i + extVal a (i+1))/(2*extMass a)) ≤ 2).length

variable {a : List ℕ}

theorem extVal_cast (a : List ℕ) (i : ℕ) : (extVal a i : ℝ) = (a.getD i 0 : ℝ)/1000000 := by
  unfold extVal; push_cast; rfl

theorem extMass_cast (a : List ℕ) : (extMass a : ℝ) = tableMass a := extVal_cast _ _

theorem extVar_cast (h : 0 < tablePieces a) : (extVar a : ℝ) = quadVar (tableProfile a) := by
  rw [tableProfile_var h, extVar]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  congr 1
  unfold tableJump tableSlope tableStep extSlope
  split_ifs <;> push_cast [extVal_cast] <;> ring

theorem extKnot_le (a : List ℕ) (r s : ℚ) : extKnot a r s ≤ tablePieces a :=
  (List.length_filter_le _ _).trans (by simp)

private theorem knot_mem (h : 0 < tablePieces a) {i : ℕ} (hi : i ≤ tablePieces a) :
    tableKnot a i ∈ Set.Icc (0:ℝ) 2 := by
  have hk : (0:ℝ) < tablePieces a := by exact_mod_cast h
  have hi : (i:ℝ) ≤ tablePieces a := by exact_mod_cast hi
  exact ⟨by unfold tableKnot; positivity, (div_le_iff₀ hk).mpr (by linarith)⟩

/-- The integral of the ramp on piece j up to knot i. -/
private theorem ramp_integral (h : 0 < tablePieces a) (i j : ℕ) :
    ∫ t in (0:ℝ)..tableKnot a i, max 0 (min 1 (tablePieces a*t/2 - j)) =
      if j < i then (2*i - 2*j - 1)/(tablePieces a:ℝ) else 0 := by
  have hk : (0:ℝ) < tablePieces a := by exact_mod_cast h
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  set c : ℝ := (tablePieces a : ℝ) with hc
  let f (t : ℝ) : ℝ := max 0 (min 1 (c*t/2 - j))
  have hcont : Continuous f := by fun_prop
  have hi (u v : ℝ) : IntervalIntegrable f volume u v := hcont.intervalIntegrable _ _
  have hzero {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 2*j/c) : ∫ t in (0:ℝ)..v, f t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro t ht
    rw [Set.uIcc_of_le hv0] at ht
    have : c*t ≤ 2*j := by
      have := (le_div_iff₀ hk).mp (ht.2.trans hv)
      linarith
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hkn : tableKnot a i = 2*i/c := rfl
  rw [hkn]
  split_ifs with hij
  · have hij : (j:ℝ) + 1 ≤ i := by exact_mod_cast hij
    have h1 : (2*j/c : ℝ) ≤ 2*(j+1)/c := div_le_div_of_nonneg_right (by linarith) hk.le
    have h2 : (2*(j+1)/c : ℝ) ≤ 2*i/c := div_le_div_of_nonneg_right (by linarith) hk.le
    have e1 : ∫ t in (2*j/c)..(2*(j+1)/c), f t = 1/c := by
      rw [intervalIntegral.integral_congr (g := fun t => c/2*t - j)]
      · rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun t : ℝ => c/2*t).intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
          intervalIntegral.integral_const, smul_eq_mul]
        field_simp
        ring
      · intro t ht
        rw [Set.uIcc_of_le h1] at ht
        have h3 := (div_le_iff₀ hk).mp ht.1
        have h4 := (le_div_iff₀ hk).mp ht.2
        simp only [f]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
    have e2 : ∫ t in (2*(j+1)/c)..(2*i/c), f t = 2*i/c - 2*(j+1)/c := by
      rw [intervalIntegral.integral_congr (g := fun _ => 1), intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
      intro t ht
      rw [Set.uIcc_of_le h2] at ht
      have h3 := (div_le_iff₀ hk).mp ht.1
      simp only [f]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    change ∫ t in (0:ℝ)..(2*i/c), f t = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (2*j/c)) (hi _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (2*j/c) (2*(j+1)/c)) (hi _ _),
      hzero (by positivity) le_rfl, e1, e2]
    field_simp
    ring
  · have hij : (i:ℝ) ≤ j := by exact_mod_cast not_lt.mp hij
    exact hzero (by positivity) (div_le_div_of_nonneg_right (by linarith) hk.le)

/-- The moment of (36) at a knot is the rational number computed from the table. -/
theorem extMom_cast (h : TableValid a) (r : ℚ) {i : ℕ} (hi : i ≤ tablePieces a) :
    (extMom a r i : ℝ) = extMoment (tableProfile a) (tableMass a) r (tableKnot a i) := by
  have hk : (0:ℝ) < tablePieces a := by exact_mod_cast h.1
  have hF := tableProfile_knot h hi
  have hI : ∫ t in (0:ℝ)..tableKnot a i, tableProfile a t =
      ∑ j ∈ range i, tableStep a j * ((2*i - 2*j - 1)/(tablePieces a:ℝ)) := by
    unfold tableProfile
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (by fun_prop : Continuous fun t : ℝ =>
        tableStep a j * max 0 (min 1 (tablePieces a*t/2 - j))).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul, ramp_integral h.1]
    rw [← sum_subset (range_subset_range.mpr hi)]
    · exact sum_congr rfl fun j hj => by rw [ite_eq_left (mem_range.mp hj)]
    · intro j _ hj
      rw [ite_eq_right (mem_range.not.mp hj), mul_zero]
  have hA : (extArea a i : ℝ) = tableKnot a i * tableProfile a (tableKnot a i) -
      ∫ t in (0:ℝ)..tableKnot a i, tableProfile a t := by
    rw [hI, hF, ← tableStep_sum h.2.1, mul_sum, ← sum_sub_distrib, extArea]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [extVal_cast, extVal_cast, tableKnot, tableStep]
    field_simp
    ring
  unfold extMom extMoment
  push_cast
  rw [hA, extMass_cast, extVal_cast, hF]

/-! ### Components and grids -/

/-- The three grids: all indices, multiples of p and nonmultiples of p. -/
inductive ExtKind
  | full
  | mult (p : ℕ)
  | non (p : ℕ)

/-- The weight of an index. -/
def ExtKind.weight : ExtKind → ℤ → ℝ
  | full => fun _ => 1
  | mult p => fun j => if (p:ℤ) ∣ j then (p:ℝ) else 0
  | non p => fun j => if (p:ℤ) ∣ j then 0 else (p:ℝ)/((p:ℝ)-1)

/-- The counting constant δ_g. -/
def ExtKind.count : ExtKind → ℚ
  | full => 1
  | mult p => p
  | non _ => 2

/-- The quadrature constant τ. -/
def ExtKind.mesh : ExtKind → ℚ
  | full => 1
  | mult p => (p:ℚ)^2
  | non p => p*(p+1)/(p-1)

def ExtKind.Valid : ExtKind → Prop
  | full => True
  | mult p => 2 ≤ p
  | non p => 2 ≤ p

instance (g : ExtKind) : Decidable g.Valid := by
  cases g <;> unfold ExtKind.Valid <;> infer_instance

theorem ExtKind.grid {g : ExtKind} (h : g.Valid) : ExtGrid g.weight (g.count : ℝ) := by
  cases g with
  | full => simpa [weight, count] using extGrid_full
  | mult p => simpa [weight, count] using extGrid_multiples (p := p) (by have : 2 ≤ p := h; omega)
  | non p => simpa [weight, count] using extGrid_nonmultiples (p := p) h

theorem ExtKind.quad {g : ExtKind} (h : g.Valid) : QuadGrid g.weight (g.mesh : ℝ) := by
  cases g with
  | full => simpa [weight, mesh] using QuadGrid.full
  | mult p => simpa [weight, mesh] using QuadGrid.multiples p h
  | non p => simpa [weight, mesh] using QuadGrid.nonmultiples p h

/-- The row with parameter r of a table, sampled on a grid. -/
def extRow (r : ℚ) (c : List ℕ × ExtKind) (x y : ℝ) : ℝ :=
  quadSample c.2.weight (quadRow (tableProfile c.1) (tableMass c.1) r x y) x y

/-- The plus row of a table, sampled on a grid. -/
def extRowPlus (c : List ℕ × ExtKind) (x y : ℝ) : ℝ :=
  quadSample c.2.weight (quadPlusRow (tableProfile c.1) x y) x y

def ExtCompValid (c : List ℕ × ExtKind) : Prop := TableValid c.1 ∧ c.2.Valid

instance (c : List ℕ × ExtKind) : Decidable (ExtCompValid c) := by
  unfold ExtCompValid; infer_instance

/-- The quadrature error of (37) times xy. -/
def extTrap (r : ℚ) (c : List ℕ × ExtKind) : ℚ :=
  c.2.mesh * (extVar c.1 + extMass c.1/r)/4

/-- The quadrature error of a plus row times xy. -/
def extTrapPlus (c : List ℕ × ExtKind) : ℚ := c.2.mesh * extVar c.1/4

variable {r : ℚ} {c : List ℕ × ExtKind} {x y : ℝ}

theorem extMom_top (h : TableValid a) (r : ℚ) :
    (extMom a r (tablePieces a) : ℝ) = extMean (tableProfile a) (tableMass a) r := by
  have hk : (0:ℝ) < tablePieces a := by exact_mod_cast h.1
  rw [extMom_cast h r le_rfl, ← extMoment_two (tableProfile_quad h) (tableMass_pos h)]
  congr 1
  unfold tableKnot
  field_simp

/-- (36) for a component, first bound. -/
theorem extRow_le (hc : ExtCompValid c) (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    extRow r c x y ≤
      (x * (extMom c.1 r (tablePieces c.1) : ℚ) + (c.2.count * extMass c.1 : ℚ))/y := by
  have h := ext_row_le (r := r) (tableProfile_quad hc.1) (tableMass_pos hc.1) (by exact_mod_cast hr)
    hx hy (ExtKind.grid hc.2)
  push_cast
  rwa [extMom_top hc.1, extMass_cast]

/-- (36) for a component, second bound. -/
theorem extRow_reverse_le (hc : ExtCompValid c) (hx : 0 < x) (hxy : x ≤ y) :
    extRow r c y x ≤ (extMass c.1 : ℚ) + (c.2.count * extVar c.1 : ℚ)/y := by
  push_cast
  rw [extMass_cast, extVar_cast hc.1.1]
  exact ext_reverse_le (tableProfile_quad hc.1) (tableMass_pos hc.1) hx hxy (ExtKind.grid hc.2)

theorem extRowPlus_le (hc : ExtCompValid c) (hx : 0 < x) (hxy : x ≤ y) :
    extRowPlus c y x ≤ (extMass c.1 : ℚ) + (c.2.count * extVar c.1 : ℚ)/y := by
  push_cast
  rw [extMass_cast, extVar_cast hc.1.1]
  exact ext_plus_le (tableProfile_quad hc.1) hx hxy (ExtKind.grid hc.2)

/-- (37) for a component in either orientation, with the parameters split at knot i. -/
theorem extRow_error (hc : ExtCompValid c) (hr : 0 < r) (hr2 : r ≤ 2) (hx : 0 < x) (hy : 0 < y)
    {i : ℕ} (hi : i ≤ tablePieces c.1) :
    extRow r c x y ≤ (extMass c.1 - extVal c.1 i : ℚ) + x/y * (extMom c.1 r i : ℚ) +
      (extTrap r c : ℚ)/(x*y) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hF := tableProfile_quad hc.1
  have hm := tableMass_pos hc.1
  have h := ext_error_row (r := r) hF hm hr' (by exact_mod_cast hr2) hx hy (ExtKind.quad hc.2)
  have h1 := extIntegral_le (hF.pairing hm) hr'.le (div_nonneg hx.le hy.le) (knot_mem hc.1.1 hi)
  rw [← extMom_cast hc.1 r hi, tableProfile_knot hc.1 hi] at h1
  refine h.trans (add_le_add (h1.trans (le_of_eq ?_)) (le_of_eq ?_))
  · push_cast
    rw [extMass_cast, extVal_cast]
  · unfold extTrap
    push_cast
    rw [extMass_cast, extVar_cast hc.1.1]
    field_simp

theorem extRow_mass_error (hc : ExtCompValid c) (hr : 0 < r) (hr2 : r ≤ 2) (hx : 0 < x)
    (hy : 0 < y) : extRow r c x y ≤ (extMass c.1 : ℚ) + (extTrap r c : ℚ)/(x*y) := by
  have h := extRow_error hc hr hr2 hx hy (Nat.zero_le _)
  have h0 : extVal c.1 0 = 0 := by
    have : c.1.getD 0 0 = 0 := hc.1.2.1
    rw [extVal, this]
    simp
  have h1 : extMom c.1 r 0 = 0 := by simp [extMom, extArea, h0]
  simpa [h0, h1] using h

theorem extRowPlus_error (hc : ExtCompValid c) (hx : 0 < x) (hxy : x ≤ y) :
    extRowPlus c y x ≤ (extMass c.1 : ℚ) + (extTrapPlus c : ℚ)/(x*y) := by
  have h := ext_error_plus (tableProfile_quad hc.1) (tableMass_pos hc.1) hx hxy
    (ExtKind.quad hc.2)
  refine h.trans (add_le_add (extMass_cast _).ge (le_of_eq ?_))
  unfold extTrapPlus
  push_cast
  rw [extVar_cast hc.1.1]
  field_simp

/-! ### Sums of components -/

/-- The sum of a rational quantity over the components. -/
def extSum (f : List ℕ × ExtKind → ℚ) (l : List (List ℕ × ExtKind)) : ℚ := (l.map f).sum

/-- A joint row with several components. -/
def extRows (r : ℚ) (l : List (List ℕ × ExtKind)) (x y : ℝ) : ℝ :=
  (l.map fun c => extRow r c x y).sum

def extRowsPlus (l : List (List ℕ × ExtKind)) (x y : ℝ) : ℝ :=
  (l.map fun c => extRowPlus c x y).sum

private theorem rows_le {l : List (List ℕ × ExtKind)} {f : List ℕ × ExtKind → ℝ}
    {A B C : List ℕ × ExtKind → ℚ} {u v : ℝ}
    (h : ∀ c ∈ l, f c ≤ (A c : ℝ) + u * (B c : ℝ) + v * (C c : ℝ)) :
    (l.map f).sum ≤ (extSum A l : ℝ) + u * (extSum B l : ℝ) + v * (extSum C l : ℝ) := by
  induction l with
  | nil => simp [extSum]
  | cons c l ih =>
    have h1 := h c (by simp)
    have h2 := ih fun d hd => h d (by simp [hd])
    simp only [extSum, List.map_cons, List.sum_cons, Rat.cast_add] at h2 ⊢
    linarith

/-! ### The check -/

/-- A test for a sum of a row (x,y), a reverse row (y,x) and k times a prime shift, at the cap
given, outside the box of §9. The cells are the equal intervals of x/y used by the check. -/
structure ExtTest where
  r : ℚ
  fwd : List (List ℕ × ExtKind)
  rev : List (List ℕ × ExtKind)
  plus : Bool
  p : ℕ
  k : ℚ
  cap : ℚ
  (X Y X0 Y0 : ℕ)
  cells : ℕ

/-- The bounded region of §9 is x ≤ X, y ≤ Y and (x ≤ X0 or y ≤ Y0). This is the rest. -/
def ExtRegion (X Y X0 Y0 : ℕ) (x y : ℝ) : Prop := ¬ (x ≤ X ∧ y ≤ Y ∧ (x ≤ X0 ∨ y ≤ Y0))

namespace ExtTest
variable (t : ExtTest)

/-- The quantity bounded by the test. -/
def value (x y : ℝ) : ℝ :=
  extRows t.r t.fwd x y + (if t.plus then extRowsPlus t.rev y x else extRows t.r t.rev y x) +
    t.k * shiftKernel t.p x y

def mean : ℚ := extSum (fun c => extMom c.1 t.r (tablePieces c.1)) t.fwd
def fast : ℚ := extSum (fun c => c.2.count * extMass c.1) t.fwd
def mass : ℚ := extSum (fun c => extMass c.1) t.rev
def slow : ℚ := extSum (fun c => c.2.count * extVar c.1) t.rev

/-- The numerator over y of the bounds (36) and (38), without the term in x. -/
def top : ℚ := t.fast + t.slow + 2*t.k/t.p

/-- The numerator over xy of the bounds (37) and (38). -/
def trap : ℚ := extSum (extTrap t.r) t.fwd +
  extSum (if t.plus then extTrapPlus else extTrap t.r) t.rev + t.k/(4*(t.p-1))

/-- The splitting point s_* in x, chosen to meet the first inequality with equality. -/
def split : ℚ := ((t.cap - t.mass)*t.Y - t.top)/t.mean

/-- The lower bound for xy in the second case. -/
def prod : ℚ := min ((t.X:ℚ)^2) (min (t.X0*t.Y0) (t.split*t.Y))

/-- The affine bound for the forward row at ratios near s. -/
def fwdBound (s : ℚ) : ℚ × ℚ :=
  (extSum (fun c => extMass c.1 - extVal c.1 (extKnot c.1 t.r s)) t.fwd,
    extSum (fun c => extMom c.1 t.r (extKnot c.1 t.r s)) t.fwd)

/-- The bound for the reverse row at ratios near s, affine in the inverse ratio. A plus row and
the interval ending at zero use the mass. -/
def revBound (s : ℚ) : ℚ × ℚ :=
  if t.plus ∨ s = 0 then (t.mass, 0) else
    (extSum (fun c => extMass c.1 - extVal c.1 (extKnot c.1 t.r s⁻¹)) t.rev,
      extSum (fun c => extMom c.1 t.r (extKnot c.1 t.r s⁻¹)) t.rev)

/-- One interval [i/m, (i+1)/m] of ratios. The two sides are convex in the ratio. -/
def cellOk (room : ℚ) (i : ℕ) : Prop :=
  let u : ℚ := i/t.cells
  let v : ℚ := (i+1)/t.cells
  let f := t.fwdBound (if i = 0 then v else (u+v)/2)
  let g := t.revBound (if i = 0 then 0 else (u+v)/2)
  0 ≤ f.2 ∧ 0 ≤ g.2 ∧ (i = 0 → g.2 = 0) ∧
    f.1 + f.2*u + (g.1 + g.2/u) ≤ room ∧ f.1 + f.2*v + (g.1 + g.2/v) ≤ room

instance (room : ℚ) (i : ℕ) : Decidable (t.cellOk room i) := by
  unfold cellOk; infer_instance

/-- The finite check. -/
def Ok : Prop :=
  (∀ c ∈ t.fwd, ExtCompValid c) ∧ (∀ c ∈ t.rev, ExtCompValid c) ∧ (t.r = 1 ∨ t.r = 2) ∧
  2 ≤ t.p ∧ 0 ≤ t.k ∧ 0 < t.Y ∧ 0 ≤ t.mean ∧ 0 ≤ t.top ∧ 0 ≤ t.trap ∧ 0 ≤ t.split ∧
  t.mass + (t.split * t.mean + t.top)/t.Y ≤ t.cap ∧ 0 < t.prod ∧ 0 < t.cells ∧
  ∀ i < t.cells, t.cellOk (t.cap - t.trap/t.prod) i

instance : Decidable t.Ok := by unfold Ok; infer_instance

end ExtTest

/-! ### Soundness -/

private theorem convex_cell {c w d u v s R : ℝ} (hu : 0 < u) (hus : u ≤ s) (hsv : s ≤ v)
    (hd : 0 ≤ d) (h1 : c + w*u + d/u ≤ R) (h2 : c + w*v + d/v ≤ R) : c + w*s + d/s ≤ R := by
  have hs := hu.trans_le hus
  have hv := hs.trans_le hsv
  have h3 : d/s ≤ d*(u+v-s)/(u*v) := by
    rw [div_le_div_iff₀ hs (mul_pos hu hv)]
    nlinarith [mul_nonneg hd (mul_nonneg (sub_nonneg.mpr hus) (sub_nonneg.mpr hsv))]
  rcases (hus.trans hsv).eq_or_lt with rfl | huv
  · rwa [le_antisymm hsv hus]
  have h4 : c + w*s + d*(u+v-s)/(u*v) =
      ((v-s)*(c + w*u + d/u) + (s-u)*(c + w*v + d/v))/(v-u) := by
    have : v - u ≠ 0 := by linarith
    field_simp
    ring
  have h5 : ((v-s)*(c + w*u + d/u) + (s-u)*(c + w*v + d/v))/(v-u) ≤ R := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hsv),
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hus)]
  linarith

private theorem cell_core {n i : ℕ} {f g : ℚ × ℚ} {room : ℚ} {s : ℝ} (hN : (0:ℝ) < n)
    (hu : (i:ℝ)/n ≤ s) (hv : s ≤ ((i:ℝ)+1)/n)
    (h : 0 ≤ f.2 ∧ 0 ≤ g.2 ∧ (i = 0 → g.2 = 0) ∧
      f.1 + f.2*((i:ℚ)/n) + (g.1 + g.2/((i:ℚ)/n)) ≤ room ∧
      f.1 + f.2*(((i:ℚ)+1)/n) + (g.1 + g.2/(((i:ℚ)+1)/n)) ≤ room) :
    (f.1:ℝ) + g.1 + f.2*s + g.2/s ≤ room := by
  obtain ⟨hf2, hg2, hz, h1, h2⟩ := h
  have hf2 : (0:ℝ) ≤ f.2 := by exact_mod_cast hf2
  have hg2 : (0:ℝ) ≤ g.2 := by exact_mod_cast hg2
  have e1 := (Rat.cast_le (K := ℝ)).mpr h1
  have e2 := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at e1 e2
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · have hz : (g.2:ℝ) = 0 := by exact_mod_cast hz h0
    rw [hz] at e2 ⊢
    simp only [zero_div, add_zero] at e2 ⊢
    linarith [mul_le_mul_of_nonneg_left hv hf2]
  · exact convex_cell (div_pos (by exact_mod_cast h0) hN) hu hv hg2 (by linarith) (by linarith)

private theorem extSum_zero (l : List (List ℕ × ExtKind)) : extSum (fun _ => 0) l = 0 := by
  simp [extSum]

namespace ExtTest
variable {t : ExtTest}

private theorem fwd_error (h : t.Ok) (hx : 0 < x) (hy : 0 < y) (ρ : ℚ) :
    extRows t.r t.fwd x y ≤ ((t.fwdBound ρ).1 : ℝ) + x/y * ((t.fwdBound ρ).2 : ℝ) +
      (x*y)⁻¹ * (extSum (extTrap t.r) t.fwd : ℝ) := by
  obtain ⟨hf, -, hr, -⟩ := h
  have hr0 : 0 < t.r := by rcases hr with h | h <;> norm_num [h]
  have hr2 : t.r ≤ 2 := by rcases hr with h | h <;> norm_num [h]
  refine rows_le fun c hc => ?_
  have h1 := extRow_error (hf c hc) hr0 hr2 hx hy (extKnot_le c.1 t.r ρ)
  rwa [div_eq_inv_mul (extTrap t.r c : ℝ)] at h1

private theorem rev_error (h : t.Ok) (hx : 0 < x) (hxy : x ≤ y) (ρ : ℚ) :
    (if t.plus then extRowsPlus t.rev y x else extRows t.r t.rev y x) ≤
      ((t.revBound ρ).1 : ℝ) + y/x * ((t.revBound ρ).2 : ℝ) +
      (x*y)⁻¹ * (extSum (if t.plus then extTrapPlus else extTrap t.r) t.rev : ℝ) := by
  obtain ⟨-, hb, hr, -⟩ := h
  have hy := hx.trans_le hxy
  have hr0 : 0 < t.r := by rcases hr with h | h <;> norm_num [h]
  have hr2 : t.r ≤ 2 := by rcases hr with h | h <;> norm_num [h]
  by_cases hp : t.plus
  · simp only [hp, ite_true, revBound, true_or]
    have := rows_le (l := t.rev) (f := fun c => extRowPlus c y x) (A := fun c => extMass c.1)
      (B := fun _ => 0) (C := extTrapPlus) (u := y/x) (v := (x*y)⁻¹) fun c hc => by
        have h1 := extRowPlus_error (hb c hc) hx hxy
        rw [div_eq_inv_mul (extTrapPlus c : ℝ)] at h1
        simpa using h1
    rwa [extSum_zero] at this
  · have key : ∀ i : List ℕ × ExtKind → ℕ, (∀ c, i c ≤ tablePieces c.1) →
        extRows t.r t.rev y x ≤ (extSum (fun c => extMass c.1 - extVal c.1 (i c)) t.rev : ℝ) +
          y/x * (extSum (fun c => extMom c.1 t.r (i c)) t.rev : ℝ) +
          (x*y)⁻¹ * (extSum (extTrap t.r) t.rev : ℝ) := fun i hi => by
      refine rows_le fun c hc => ?_
      have h1 := extRow_error (hb c hc) hr0 hr2 hy hx (hi c)
      rwa [div_eq_inv_mul (extTrap t.r c : ℝ), mul_comm y x] at h1
    simp only [hp, revBound, false_or, Bool.false_eq_true, ite_false]
    by_cases h0 : ρ = 0
    · simp only [h0, ite_true]
      have h1 : extRows t.r t.rev y x ≤ (extSum (fun c => extMass c.1) t.rev : ℝ) +
          y/x * (extSum (fun _ => 0) t.rev : ℝ) +
          (x*y)⁻¹ * (extSum (extTrap t.r) t.rev : ℝ) := by
        refine rows_le fun c hc => ?_
        have h1 := extRow_mass_error (hb c hc) hr0 hr2 hy hx
        rw [div_eq_inv_mul (extTrap t.r c : ℝ), mul_comm y x] at h1
        simpa using h1
      rwa [extSum_zero] at h1
    · simp only [h0, ite_false]
      exact key _ fun c => extKnot_le c.1 t.r ρ⁻¹

/-- The case xy ≥ prod, by (37) and the second bound of (38). -/
private theorem value_far (h : t.Ok) (hx : 0 < x) (hxy : x ≤ y) (hP : (t.prod : ℝ) ≤ x*y) :
    t.value x y ≤ t.cap := by
  have hy := hx.trans_le hxy
  have hN : (0:ℝ) < t.cells := by exact_mod_cast h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hP0 : (0:ℝ) < t.prod := by exact_mod_cast h.2.2.2.2.2.2.2.2.2.2.2.1
  have hT : (0:ℝ) ≤ t.trap := by exact_mod_cast h.2.2.2.2.2.2.2.2.1
  have hp : 2 ≤ t.p := h.2.2.2.1
  have hp' : (2:ℝ) ≤ t.p := by exact_mod_cast hp
  have hk : (0:ℝ) ≤ t.k := by exact_mod_cast h.2.2.2.2.1
  set s := x/y with hs
  have hs0 : 0 < s := div_pos hx hy
  have hs1 : s ≤ 1 := (div_le_one hy).mpr hxy
  have hc0 : 0 < ⌈s*t.cells⌉₊ := Nat.ceil_pos.mpr (mul_pos hs0 hN)
  obtain ⟨i, hi⟩ : ∃ i, ⌈s*t.cells⌉₊ = i+1 := ⟨_, (Nat.succ_pred_eq_of_pos hc0).symm⟩
  have hiN : i < t.cells := by
    have : ⌈s*t.cells⌉₊ ≤ t.cells := Nat.ceil_le.mpr (by nlinarith)
    omega
  have hv : s ≤ ((i:ℝ)+1)/t.cells := by
    rw [le_div_iff₀ hN]
    have := Nat.le_ceil (s*t.cells)
    rw [hi] at this
    exact_mod_cast this
  have hu : (i:ℝ)/t.cells ≤ s := by
    rw [div_le_iff₀ hN]
    exact (Nat.lt_ceil.mp (by omega : i < ⌈s*t.cells⌉₊)).le
  have hcell := h.2.2.2.2.2.2.2.2.2.2.2.2.2 i hiN
  have hf := fwd_error h hx hy
    (if i = 0 then ((i:ℚ)+1)/t.cells else ((i:ℚ)/t.cells+((i:ℚ)+1)/t.cells)/2)
  have hg := rev_error h hx hxy (if i = 0 then 0 else ((i:ℚ)/t.cells+((i:ℚ)+1)/t.cells)/2)
  unfold cellOk at hcell
  dsimp only at hcell
  generalize t.fwdBound (if i = 0 then ((i:ℚ)+1)/t.cells else
    ((i:ℚ)/t.cells+((i:ℚ)+1)/t.cells)/2) = f at hcell hf
  generalize t.revBound (if i = 0 then 0 else
    ((i:ℚ)/t.cells+((i:ℚ)+1)/t.cells)/2) = g at hcell hg
  have main := cell_core hN hu hv hcell
  push_cast at main
  have hxy0 := mul_pos hx hy
  have hsh : t.k * shiftKernel t.p x y ≤ (x*y)⁻¹ * (t.k/(4*(t.p-1)) : ℝ) := by
    refine (mul_le_mul_of_nonneg_left ((ext_shiftKernel_le hp hx hxy).trans (min_le_right _ _))
      hk).trans (le_of_eq ?_)
    have : (t.p:ℝ)-1 ≠ 0 := by linarith
    field_simp
  have htr : (x*y)⁻¹ * (t.trap:ℝ) ≤ t.trap/t.prod := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hP0 hP) hT
  have htt : (t.trap:ℝ) = extSum (extTrap t.r) t.fwd +
      extSum (if t.plus then extTrapPlus else extTrap t.r) t.rev + t.k/(4*(t.p-1)) := by
    unfold trap; push_cast; rfl
  have hys : y/x = s⁻¹ := by rw [hs, inv_div]
  have htt' := congrArg (fun z => (x*y)⁻¹ * z) htt
  simp only [mul_add] at htt'
  rw [hys] at hg
  rw [← hs] at hf
  unfold value
  rw [div_eq_inv_mul (g.2:ℝ) s] at main
  linarith

/-- The case y > Y, x ≤ s_*, by (36) and the first bound of (38). -/
private theorem value_near (h : t.Ok) (hx : 0 < x) (hxy : x ≤ y) (hY : (t.Y:ℝ) < y)
    (hs : x ≤ t.split) : t.value x y ≤ t.cap := by
  have hy := hx.trans_le hxy
  obtain ⟨hf, hb, hr, hp, hk, hY0, hm, ht, -, -, hc, -⟩ := h
  have hr0 : 0 < t.r := by rcases hr with h | h <;> norm_num [h]
  have hp' : (2:ℝ) ≤ t.p := by exact_mod_cast hp
  have hk' : (0:ℝ) ≤ t.k := by exact_mod_cast hk
  have hm' : (0:ℝ) ≤ t.mean := by exact_mod_cast hm
  have ht' : (0:ℝ) ≤ t.top := by exact_mod_cast ht
  have hY' : (0:ℝ) < t.Y := by exact_mod_cast hY0
  have h1 : extRows t.r t.fwd x y ≤ (extSum (fun _ => 0) t.fwd : ℝ) + x/y * (t.mean : ℝ) +
      y⁻¹ * (t.fast : ℝ) := by
    refine rows_le fun c hc => (extRow_le (hf c hc) hr0 hx hy).trans (le_of_eq ?_)
    push_cast
    ring
  have h2 : (if t.plus then extRowsPlus t.rev y x else extRows t.r t.rev y x) ≤
      (t.mass : ℝ) + 0 * (extSum (fun _ => 0) t.rev : ℝ) + y⁻¹ * (t.slow : ℝ) := by
    split_ifs
    · refine rows_le fun c hc => (extRowPlus_le (hb c hc) hx hxy).trans (le_of_eq ?_)
      push_cast
      ring
    · refine rows_le fun c hc => (extRow_reverse_le (hb c hc) hx hxy).trans (le_of_eq ?_)
      push_cast
      ring
  have h3 : t.k * shiftKernel t.p x y ≤ y⁻¹ * (2*t.k/t.p : ℝ) := by
    refine (mul_le_mul_of_nonneg_left ((ext_shiftKernel_le hp hx hxy).trans (min_le_left _ _))
      hk').trans (le_of_eq ?_)
    field_simp
  rw [extSum_zero] at h1 h2
  have h4 : (x*t.mean + t.top)/y ≤ (t.split*t.mean + t.top)/(t.Y:ℝ) :=
    div_le_div₀ (add_nonneg (mul_nonneg (hx.le.trans hs) hm') ht')
      (by gcongr) hY' hY.le
  have h5 : (t.mass:ℝ) + (t.split*t.mean + t.top)/(t.Y:ℝ) ≤ t.cap := by exact_mod_cast hc
  have h6 : (t.top:ℝ) = t.fast + t.slow + 2*t.k/t.p := by unfold top; push_cast; rfl
  have h7 : (x*t.mean + t.top)/y = x/y*t.mean + y⁻¹*(t.fast:ℝ) + y⁻¹*(t.slow:ℝ) +
      y⁻¹*(2*t.k/t.p) := by rw [h6]; ring
  unfold value
  push_cast at h1 h2
  linarith

/-- The finite check proves its inequality at every pair 0 < x ≤ y outside the bounded box. -/
theorem value_le (h : t.Ok) (hx : 0 < x) (hxy : x ≤ y) (hR : ExtRegion t.X t.Y t.X0 t.Y0 x y) :
    t.value x y ≤ t.cap := by
  have hy := hx.trans_le hxy
  have hs0 : (0:ℝ) ≤ t.split := by exact_mod_cast h.2.2.2.2.2.2.2.2.2.1
  have hmin : (t.prod:ℝ) = min ((t.X:ℝ)^2) (min (t.X0*t.Y0) (t.split*t.Y)) := by
    unfold prod; push_cast; rfl
  by_cases hY : (t.Y:ℝ) < y
  · by_cases hs : x ≤ t.split
    · exact value_near h hx hxy hY hs
    · refine value_far h hx hxy (hmin.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ?_)))
      exact mul_le_mul (not_le.mp hs).le hY.le (Nat.cast_nonneg _) hx.le
  · refine value_far h hx hxy (hmin.le.trans ?_)
    by_cases hX : x ≤ t.X
    · have h1 : ¬ (x ≤ t.X0 ∨ y ≤ t.Y0) := fun h' => hR ⟨hX, not_lt.mp hY, h'⟩
      push Not at h1
      exact (min_le_right _ _).trans ((min_le_left _ _).trans
        (mul_le_mul h1.1.le h1.2.le (Nat.cast_nonneg _) hx.le))
    · have h1 := (not_le.mp hX).le
      refine (min_le_left _ _).trans ?_
      rw [sq]
      exact mul_le_mul h1 (h1.trans hxy) (Nat.cast_nonneg _) hx.le

end ExtTest

end LonelyRunner.Gain55
