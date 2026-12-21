module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section
noncomputable section
namespace DefectShifts

/-- Distance from `x` to the nearest integer, written `‖x‖` in the paper.
The value does not depend on how `round` breaks ties. -/
def distZ (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- At time `t` every runner of `V` is at distance at least `r` from the
origin. The runner of speed `v` is at position `v * t - a v`, so `a v` is
the negative of its start in the paper's convention `v t + α_v`. Only the
values of `a` on `V` matter. -/
def Good (V : Finset ℕ) (a : ℕ → ℝ) (r t : ℝ) : Prop :=
  ∀ v ∈ V, r ≤ distZ (v * t - a v)

/-- `r` is the maximum over real times of the least distance: at every
time some runner is within `r`, and at some time all runners are at
distance at least `r`. For nonempty `V` this says `L(V; a) = r` in the
paper's notation, since reversing time gives `L(V; -a) = L(V; a)`. It is
false for every `r` when `V` is empty. -/
def Exact (V : Finset ℕ) (a : ℕ → ℝ) (r : ℝ) : Prop :=
  (∀ t : ℝ, ∃ v ∈ V, distZ (v * t - a v) ≤ r) ∧ ∃ t, Good V a r t

/-- The half-integer start `β_B`: runners in `B` start at `1/2`, all
other runners at `0`. -/
def half (B : Finset ℕ) (v : ℕ) : ℝ := if v ∈ B then 1/2 else 0

/-- The start `a e_u + b e_w`: runner `u` starts at `a`, runner `w` at
`b`, all others at `0`. If `u = w` the value there is `a`. -/
def pair (u w : ℕ) (a b : ℝ) (v : ℕ) : ℝ :=
  if v = u then a else if v = w then b else 0

/-- The times on the circle `ℝ/ℤ` at which some runner of `V` is at the
origin, when the runner of speed `v` passes the origin at time `a v`. It
is the union over `v ∈ V` of the cosets `a v + (1/v)ℤ/ℤ`, the set `𝒞(α)`
of the paper for `α_v = -(v • a v)`. It is finite when every speed is
positive and is the whole circle when `0 ∈ V`. -/
def centers (V : Finset ℕ) (a : ℕ → AddCircle (1:ℝ)) : Set (AddCircle (1:ℝ)) :=
  {x | ∃ v ∈ V, v • (x-a v) = 0}

/-- The least speed of a runner of `V` at the origin at time `x`, written
`m(x)` in the paper. By the convention for `sInf` on `ℕ` it is `0` when
no runner is at the origin at `x`. It is used only for `x ∈ centers V a`. -/
def slow (V : Finset ℕ) (a : ℕ → AddCircle (1:ℝ)) (x : AddCircle (1:ℝ)) : ℕ :=
  sInf {v : ℕ | v ∈ V ∧ v • (x-a v) = 0}

/-- The zero-scale collision count `k_eff`, the sum of `1 / m(x)` over
`x ∈ centers V a`. `∑ᶠ` is Mathlib's `finsum`, which is `0` when
infinitely many terms are nonzero. When every speed is positive the index
set is finite and this is the ordinary finite sum. -/
def effective (V : Finset ℕ) (a : ℕ → AddCircle (1:ℝ)) : ℝ :=
  ∑ᶠ x : ↥(centers V a), 1/(slow V a x : ℝ)

/-- The start `β_B + a e_u`. When `u ∈ B` and `a = 1/2` the value at `u`
is `1`, which is the start `0` modulo one. -/
def slide (B : Finset ℕ) (u : ℕ) (a : ℝ) (v : ℕ) : ℝ :=
  half B v + if v = u then a else 0

/-- `L_half(V)`, the least of the values `L(V; β_B)` over `B ⊆ V`,
defined as the infimum of the set of exact values. For nonempty `V` that
set is nonempty, finite and bounded below by `0`, so the infimum is a
minimum. Real `sInf` of the empty set is `0`, which occurs for `V = ∅`. -/
def halfLevel (V : Finset ℕ) : ℝ :=
  sInf {r : ℝ | ∃ B ⊆ V, Exact V (half B) r}

theorem half_shift_six_exact :
    Exact {1,2,3,4,6,9} (half {2,3,4,6}) (3/22) ∧ (3:ℝ)/22 < 1/7 := by sorry

theorem two_defect_beats_half :
    Exact {1,2,3,5} (pair 1 3 (1/12) (1/12)) (17/72) ∧
    Exact {1,2,3,5} (pair 1 3 0 0) (1/4) ∧
    Exact {1,2,3,5} (pair 1 3 0 (1/2)) (1/3) ∧
    Exact {1,2,3,5} (pair 1 3 (1/2) 0) (2/7) ∧
    Exact {1,2,3,5} (pair 1 3 (1/2) (1/2)) (1/4) ∧
    (17:ℝ)/72 < min (1/4) (min (1/3) (2/7)) := by sorry

theorem other_half_smaller :
    Exact {1,2,3,5} (half {2,3}) (3/14) ∧ (3:ℝ)/14 < 17/72 := by sorry

theorem one_defect_fold (V B : Finset ℕ) (u : ℕ) (hu : u ∈ V)
    (_hp : ∀ v ∈ V, 0 < v) (a r t : ℝ) (h : Good V (half B) r t) :
    ∃ s, Good V (fun v => half B v + if v = u then a else 0)
      (min r (1/2 - distZ a)) s := by sorry

theorem fold_quarter (V : Finset ℕ) (u : ℕ) (hu : u ∈ V)
    (hp : ∀ v ∈ V, 0 < v) (a r : ℝ)
    (h : ∀ B ⊆ V, ∃ t, Good V (half B) r t) :
    ∃ s, Good V (fun v => if v = u then a else 0) (min r (1/4)) s := by sorry

theorem consecutive_defect_sharp (k : ℕ) (hk : 0 < k) :
    Exact (Finset.Icc 1 k) (fun _ => 0) (1/((k:ℝ)+1)) := by sorry

theorem residue_survival_one_defect (V : Finset ℕ) (q : ℤ) (p : 6 ≤ q)
    (_card : (V.card : ℤ) + 1 = q) (nz : ∀ v ∈ V, 0 < (v:ℤ)%q)
    (inj : Set.InjOn (fun v : ℕ => (v:ℤ)%q) ↑V)
    (u : ℕ) (hu : u ∈ V) (a : ℝ) :
    ∃ t, Good V (fun v => if v = u then a else 0) (1/(q:ℝ)) t := by sorry

theorem residue_survival_two_defect_even (V : Finset ℕ) (q : ℤ) (p : 7 ≤ q)
    (o : q%2 = 1) (_card : (V.card : ℤ) + 1 = q) (nz : ∀ v ∈ V, 0 < (v:ℤ)%q)
    (inj : Set.InjOn (fun v : ℕ => (v:ℤ)%q) ↑V)
    (u w : ℕ) (hu : u ∈ V) (hw : w ∈ V) (ne : u ≠ w) (a b : ℝ) :
    ∃ t, Good V (pair u w a b) (1/(q:ℝ)) t := by sorry

theorem half_shift_reflection_iff (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v) (a : ℕ → ℝ)
    (s : ℝ) :
    (∀ t r : ℝ, Good V a r (s-t) ↔ Good V a r (s+t)) ↔
      ∀ v ∈ V, ∃ n : ℤ, 2*(a v - v*s) = n := by sorry

theorem half_coset_dictionary (V B : Finset ℕ) (ne : V.Nonempty)
    (hp : ∀ v ∈ V, 0 < v) (d : ℝ) :
    (∃ t, Good V (half B) ((1-d)/2) t) ↔
    ∃ n : ℕ → ℤ, (∀ v ∈ V, n v % 2 = if v ∈ B then 0 else 1) ∧
      ∀ u ∈ V, ∀ v ∈ V, |(v:ℝ)*n u - u*n v| ≤ d*(u+v) := by sorry

theorem cyclic_compression (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v)
    (a : ℕ → AddCircle (1:ℝ)) :
    (centers V 0).ncard ≤ (centers V a).ncard := by sorry

theorem collision_count_minimality (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v)
    (a : ℕ → AddCircle (1:ℝ)) :
    effective V 0 ≤ effective V a := by sorry

theorem collision_bound (V : Finset ℕ) (ne : V.Nonempty) (hp : ∀ v ∈ V, 0 < v)
    (a : ℕ → ℝ) :
    ∃ r : ℝ, Exact V a r ∧
      1/(2 * effective V (fun v => ((a v/v:ℝ):AddCircle (1:ℝ)))) ≤ r := by sorry

theorem fold_envelope (V B : Finset ℕ) (u : ℕ) (hu : u ∈ V)
    (hp : ∀ v ∈ V, 0 < v) (a : ℝ) :
    ∃ r s w : ℝ, Exact V (half B) r ∧ Exact V (slide B u (1/2)) s ∧
      Exact V (slide B u a) w ∧
      max (min r (1/2-distZ a)) (min s (distZ a)) ≤ w ∧
      min (1/4) (min r s) ≤ max (min r (1/2-distZ a)) (min s (distZ a)) := by sorry

theorem fold_half_level (V : Finset ℕ) (u : ℕ) (hu : u ∈ V)
    (hp : ∀ v ∈ V, 0 < v) (a : ℝ) :
    ∃ t, Good V (fun v => if v = u then a else 0) (min (halfLevel V) (1/4)) t := by sorry

theorem coordinate_minima (u : ℕ) (hu : u ∈ ({1,2,3,4,6,9} : Finset ℕ)) (a : ℝ) :
    Exact {1,2,3,4,6,9} (half ∅) (1/5) ∧
    (∃ t, Good {1,2,3,4,6,9} (slide ∅ u a) (1/5) t) ∧
    (∃ t, Good {1,2,3,4,6,9} (slide {2,3,4,6} u a) (3/22) t) := by sorry

end DefectShifts
