module

public import UniformCount.Divisor
public import UniformCount.Sharp
public import UniformCount.Shift
public import UniformCount.Sections
public import UniformCount.PoolBound
public import UniformCount.RowReduction
public import UniformCount.PlanarSlices
public import UniformCount.FullRank
public import UniformCount.LiftConcentration
public import UniformCount.Horizontal
public import UniformCount.SiteFill
public import UniformCount.FullTransfer
public import UniformCount.PlaneLimits
public import UniformCount.Survival
public import UniformCount.PlaneReduction
public import UniformCount.SelectionReduction
public import UniformCount.NormalizedCase
public import UniformCount.BoundaryGrowth
public import UniformCount.ShortSlices
public import UniformCount.SelectionPlane
public import UniformCount.SecondCount
public import UniformCount.Selection

/-!
# Proof map for the two uniform theorems

* Sharpness and the lower bound follow from `sharp`, `lower_bound`, `real_lower`.
* Groups §1 uses `delete_step`, `aperiodic`, `residual_marks`, `power_step`.
* Groups (1) is `plane_packs` and `box_packs`. For prime-power cubes use
  `cube_factors`, `subgroup_packing_data`, `subgroup_density` and `Packs.marks`.
* Projection §3 is `Switch.pool_bound` given labeled covering pools and a
  fillable site. §§4–5 use `digit_growth`, `pool_test`, `row_or_descent` and
  `first_projection`. The latter completes the dimension-zero stage.
* Limits §6 uses `lift_concentration` and `full_rank_round`. For §7 use
  `interval_cosets` and `planar_slices`. The lattice results proved here
  include `supported_line` and `translated_plane_long`.
* Limits §9 uses `composite_zero_strong`, `advance`, `uniform_powers`.
* Theorem 2 uses `projectionInput` and `count_asymptotic`. Theorem 1
  follows by `davenport_of_count` and `uniform_davenport`.

The divisor argument (`large_divisor`, `block_descent`, `count_transfer`)
allows the projection proof to work at prime powers alone.
`carry_polynomial` and `prime_count` dispose of q = p even for nonsplit
extensions.

`projection_of_plane` reduces the projection exclusion to `PlaneCase`.
`second_projection` finishes dimension one via `Row.upgrade`. In arbitrary
dimension `Columns.projected` factors through the column lattice,
`Columns.incidence` records marks, and `Columns.round_fibre` and
`Columns.realize_site` give the filling argument. `Columns.plane_span`
proves (2) in dimension two. `plane_line`, `plane_zero` and
`Columns.survival` give finite estimates in §§7–8. `Columns.full_transfer`
applies `Columns.selection` in Limits §6. `horizontal` implements
the final packet step of §8. `third_split` finishes dimension
two. `plane_of_planar` combines its alternatives. `Width.normalize`
establishes the moving-lattice estimate in integer coordinates.
`Columns.planar_width` applies it to the actual classes and quotient.
`normalized_case` and `planar_case` close the terminal planar branch
using a finite mesh, the first positive level and the packet bound.
`Columns.supported_plane` proves the rank-two selection theorem.
In rank three, `Columns.eight_failure` reduces to rational weights
on at most eight columns while preserving integer support.
`Columns.critical_one` uses reflection and determinant descent.
For two and three allowed marks, `Columns.Few.compress` minimizes
energy in the generated lattice. The face comparison in
`Columns.Conflict.no_zero` recovers a supported zero modulo three
in `Columns.critical_two`. For three marks, `Columns.Few.full`
gives an empty hull with eight vertices. Two unimodular layers,
planar slices and the short cyclic orders give `Columns.critical_three`.
The diagonal argument gives `Columns.critical_four` and the
eight-direction bound gives `Columns.critical_five` for every
larger index. Together they yield `Columns.selection`.
-/

public section
namespace UniformCount

/-- The cutoff for each fixed m may depend on m and ε only. -/
structure ProjectionInput : Prop where
  exclusion : ∀ m : ℕ, 2 ≤ m → m < 2 * 10^114 → ProjectionCase m

theorem projection_one : ProjectionCase 1 := by
  intro ε hε
  obtain ⟨N,hN⟩ := first_power ε hε
  refine ⟨N,?_⟩
  intro p k hp hn n q hq _ G _ _ ι π hi hs he r a hr _ A hA h0 _ ha _
  rcases hN p k hp hn q hq hq G ι π hi hs he r a hr with ⟨s,hne,hz⟩|⟨B,hB,h⟩
  · exact h0 (ha 0 ⟨s,hne,hz.trans (map_zero ι).symm⟩)
  have hsub : B ⊆ A := fun c hc => ha c (h c hc)
  have := Finset.card_le_card hsub
  omega

/-- The two-row exclusion, including the one-mark base case. -/
theorem plane_exclusion {m : ℕ} (hm : 1 ≤ m) : PlaneCase m := by
  rcases eq_or_lt_of_le hm with rfl|hl
  · intro ε hε
    obtain ⟨N,hN⟩ := projection_one ε hε
    refine ⟨1,le_rfl,fun _ _ => ⟨N,?_⟩⟩
    intro p k hp hn n q hq hpq G _ _ ι π hi hs he r a hr hz A hA h0 hper ha hu
    exact (hN p k hp hn q hq hpq G ι π hi hs he r a hr hz A hA h0 hper ha hu).elim
  exact plane_of_selection hl (Columns.selection hm)

theorem projection_exclusion {m : ℕ} (hm : 1 ≤ m) : ProjectionCase m := by
  rcases eq_or_lt_of_le hm with rfl|hl
  · exact projection_one
  exact projection_of_plane hl (plane_exclusion hm)

theorem projectionInput : ProjectionInput :=
  ⟨fun _ hm _ => projection_exclusion (by omega)⟩

end UniformCount
