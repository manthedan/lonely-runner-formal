module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
noncomputable section
namespace UniformFreeShift

/-- The circle `ℝ/ℤ`. Its norm `‖x‖` is the distance from `x` to the nearest
integer. -/
abbrev Circ : Type := UnitAddCircle

/-- The free-shift separation `min_α max_{s,t} min_i ‖s + α_i + φ_i(t)‖` of
runners `i : ι` with motions `φ_i : T → ℝ/ℤ`. The common shift `s` and the
phases `α_i` range over the circle. `⨅` and `⨆` are the infimum and supremum
of real numbers. All values lie in `[0, 1/2]`, so for nonempty `ι` and `T`
these are the true infimum and supremum. -/
def freeSep {ι T : Type*} (φ : ι → T → Circ) : ℝ :=
  ⨅ α : ι → Circ, ⨆ p : Circ × T, ⨅ i, ‖p.1 + α i + φ i p.2‖

/-- `Γ(V)` for a finite set `V` of integers: the runner `v ∈ V` moves by
`v t`, with time `t ∈ ℝ/ℤ`. -/
def Gamma (V : Finset ℤ) : ℝ := freeSep fun (v : V) (t : Circ) => v.1 • t

/-- `Γ(V)` for a finite set `V` of vectors in `ℤ^r`: the runner `v ∈ V` moves
by `⟨v, t⟩ = ∑ j, v j t_j`, with time `t ∈ (ℝ/ℤ)^r`. -/
def GammaRank {r : ℕ} (V : Finset (Fin r → ℤ)) : ℝ :=
  freeSep fun (v : V) (t : Fin r → Circ) => ∑ j, v.1 j • t j

/-- `Γ` for real speeds `v_1, …, v_k`, with the supremum over real time. -/
def GammaReal {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  freeSep fun (i : Fin k) (t : ℝ) => ((v i * t : ℝ) : Circ)

/-- `a_k`, the infimum of `k Γ(V)` over all sets `V` of `k` integers. -/
def aConst (k : ℕ) : ℝ := ⨅ V : {V : Finset ℤ // V.card = k}, (k : ℝ) * Gamma V.1

/-- The forward distance in `[0, 1)` on the circle from runner `i` to runner
`j` at time `t`, when runner `i` is at `α_i + v_i t`. The rescaled distance of
Section 2 of the paper is `k` times this. -/
def gap {k : ℕ} (v : Fin k → ℤ) (α : Fin k → ℝ) (i j : Fin k) (t : ℝ) : ℝ :=
  Int.fract (α j + v j * t - (α i + v i * t))

/-- Runner `j` is the successor of runner `i` at time `t`: every third runner
is strictly further from `i` in the forward direction. -/
def IsNext {k : ℕ} (v : Fin k → ℤ) (α : Fin k → ℝ) (i j : Fin k) (t : ℝ) : Prop :=
  i ≠ j ∧ ∀ m, m ≠ i → m ≠ j → gap v α i j t < gap v α i m t

/-- Runner `i` lies in the window `[z, z + 1/k)` at time `t`. This is the
window `[z, z + 1)` of the paper on the circle of length `k`. -/
def InWindow {k : ℕ} (v : Fin k → ℤ) (α : Fin k → ℝ) (z t : ℝ) (i : Fin k) : Prop :=
  Int.fract (α i + v i * t - z) < 1 / k

/-- `(i, j)` is a join for the length `b` at time `t`. The forward distance
`x` from `i` to `j` satisfies `0 < x < 1/k`, and `j` is the successor of `i`
at the time when this distance, followed linearly from time `t`, equals
`b/k`. -/
def IsJoin {k : ℕ} (v : Fin k → ℤ) (α : Fin k → ℝ) (b t : ℝ) (i j : Fin k) : Prop :=
  0 < gap v α i j t ∧ gap v α i j t < 1 / k ∧
    IsNext v α i j (t + (b / k - gap v α i j t) / (v j - v i))

/-- The six elements of `S` form an arithmetic progression with nonzero
common difference. -/
def IsSixAP {G : Type*} [AddCommGroup G] (S : Set G) : Prop :=
  ∃ a d : G, d ≠ 0 ∧ S = {a, a + d, a + 2 • d, a + 3 • d, a + 4 • d, a + 5 • d}

/-- `V` is a copy of `P` up to translation and nonzero dilation by integers. -/
def IsCopy (P V : Finset ℤ) : Prop := ∃ a b : ℤ, b ≠ 0 ∧ V = P.image fun x => a + b * x

/-- The grid `{0, 1} × {0, 1, …, n - 1}` in `ℤ²`. -/
def grid (n : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset ![{0, 1}, Finset.Ico 0 (n : ℤ)]

/-- The values `k Γ(V)` over all sets `V` of `k` integer vectors, of any
length `r`, that do not lie on a line of `ℝ^r`. -/
def offLineValues (k : ℕ) : Set ℝ :=
  {x | ∃ (r : ℕ) (V : Finset (Fin r → ℤ)), V.card = k ∧
    ¬ Collinear ℝ ((fun (u : Fin r → ℤ) (j : Fin r) => (u j : ℝ)) '' (V : Set (Fin r → ℤ))) ∧
    x = k * GammaRank V}

/-- `L(v; α) = sup_{t ≥ 0} min_i ‖v_i t + α_i‖` for real speeds, without the
free shift. -/
def L {k : ℕ} (v : Fin k → ℝ) (α : Fin k → Circ) : ℝ :=
  ⨆ t : Set.Ici (0 : ℝ), ⨅ i, ‖((v i * t : ℝ) : Circ) + α i‖

/-- `L₁(v; α) = max_{0 ≤ t ≤ 1} min_i ‖v_i t + α_i‖`. -/
def L1 {k : ℕ} (v : Fin k → ℝ) (α : Fin k → Circ) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) 1, ⨅ i, ‖((v i * t : ℝ) : Circ) + α i‖

/-- The values `k L₁(v; α)` over all distinct real speeds `v_i ≥ 1` and all
phases. -/
def windowValues (k : ℕ) : Set ℝ :=
  {x | ∃ (v : Fin k → ℝ) (α : Fin k → Circ),
    Function.Injective v ∧ (∀ i, 1 ≤ v i) ∧ x = k * L1 v α}

/-- Theorem 1.1, the explicit bound. -/
theorem uniform_separation (k : ℕ) (hk : 3 ≤ k) :
    1 + 1 / 2 * (10 : ℝ) ^ (-600 : ℤ) ≤ aConst k := by sorry

/-- Theorem 1.1, first sentence. -/
theorem one_lt_iInf_aConst : 1 < ⨅ k : {k : ℕ // 3 ≤ k}, aConst k := by sorry

/-- Theorem 1.1 in terms of arcs: at some time the arc from some runner to the
next one is longer than `(2 + 10⁻⁶⁰⁰) / k`. -/
theorem exists_large_gap (k : ℕ) (hk : 3 ≤ k) (v : Fin k → ℤ) (hv : Function.Injective v)
    (α : Fin k → ℝ) :
    ∃ i j t, IsNext v α i j t ∧ (2 + (10 : ℝ) ^ (-600 : ℤ)) / k < gap v α i j t := by sorry

/-- The bound of Theorem 1.1 for integer vectors of any length. -/
theorem uniform_separation_rank (r : ℕ) (V : Finset (Fin r → ℤ)) (hV : 3 ≤ V.card) :
    1 + 1 / 2 * (10 : ℝ) ^ (-600 : ℤ) ≤ V.card * GammaRank V := by sorry

/-- The bound of Theorem 1.1 for distinct real speeds and real time. -/
theorem uniform_separation_real (k : ℕ) (hk : 3 ≤ k) (v : Fin k → ℝ)
    (hv : Function.Injective v) :
    1 + 1 / 2 * (10 : ℝ) ^ (-600 : ℤ) ≤ k * GammaReal v := by sorry

/-- Theorem 1.2 (i): `k Γ(V) ≥ a_k` in every rank, and the infimum is `a_k`. -/
theorem isGLB_rank (k : ℕ) (hk : 1 ≤ k) :
    IsGLB {x : ℝ | ∃ (r : ℕ) (V : Finset (Fin r → ℤ)), V.card = k ∧ x = k * GammaRank V}
      (aConst k) := by sorry

/-- Theorem 1.2 (ii), with `D = max V - min V` and `m = (min V + max V) / 2`. -/
theorem shifted_lower_bound (V : Finset ℤ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v)
    (α : V → Circ) :
    aConst V.card - V.card * ((V.max' hV : ℝ) - V.min' hV) /
        (4 * (((V.min' hV : ℝ) + V.max' hV) / 2)) ≤
      V.card * ⨆ t : Circ, ⨅ v : V, ‖α v + v.1 • t‖ := by sorry

/-- Theorem 1.2 (iii), with equality at `n = 2`. -/
theorem grid_lower :
    (∀ n : ℕ, 2 ≤ n → 1 + (n : ℝ) / (4 * (n - 1)) ≤ 2 * n * GammaRank (grid n)) ∧
    4 * GammaRank (grid 2) = 3 / 2 := by sorry

/-- Theorem 1.3 for six integers: `a_6 = 48/35`, attained exactly by six-term
arithmetic progressions. -/
theorem aConst_six_eq :
    aConst 6 = 48 / 35 ∧
    ∀ V : Finset ℤ, V.card = 6 → (6 * Gamma V = 48 / 35 ↔ IsSixAP (V : Set ℤ)) := by sorry

/-- Theorem 1.3 for six distinct integer vectors of any length. -/
theorem six_rank (r : ℕ) (V : Finset (Fin r → ℤ)) (hV : V.card = 6) :
    48 / 35 ≤ 6 * GammaRank V ∧
    (6 * GammaRank V = 48 / 35 ↔ IsSixAP (V : Set (Fin r → ℤ))) := by sorry

/-- Theorem 1.3 for six distinct real speeds and real time. -/
theorem six_real (v : Fin 6 → ℝ) (hv : Function.Injective v) :
    48 / 35 ≤ 6 * GammaReal v ∧
    (6 * GammaReal v = 48 / 35 ↔ IsSixAP (Set.range v)) := by sorry

/-- Theorem 1.3, the complete list of sets of six integers below `24/17`. -/
theorem six_lt_iff (V : Finset ℤ) (hV : V.card = 6) :
    6 * Gamma V < 24 / 17 ↔
      IsCopy {0, 1, 2, 3, 4, 5} V ∨ IsCopy {0, 1, 2, 4, 5, 6} V ∨
      IsCopy {0, 1, 2, 3, 4, 6} V ∨ IsCopy {0, 1, 2, 3, 4, 7} V := by sorry

/-- Theorem 1.3, the values on the list and at the boundary. The last clause
says that copies have the same value. -/
theorem six_values :
    6 * Gamma {0, 1, 2, 3, 4, 5} = 48 / 35 ∧
    6 * Gamma {0, 1, 2, 4, 5, 6} = 18 / 13 ∧
    6 * Gamma {0, 1, 2, 3, 4, 6} = 7 / 5 ∧
    6 * Gamma {0, 1, 2, 3, 4, 7} = 7 / 5 ∧
    6 * Gamma {0, 1, 2, 5, 6, 7} = 24 / 17 ∧
    ∀ P V : Finset ℤ, IsCopy P V → Gamma V = Gamma P := by sorry

/-- Theorem 1.3, the minima over sets that are not on a line, and the
`2 × 3` grid. -/
theorem noncollinear_minima :
    IsLeast (offLineValues 3) (3 / 2) ∧
    IsLeast (offLineValues 4) (3 / 2) ∧
    IsLeast (offLineValues 5) (25 / 16) ∧
    IsLeast (offLineValues 6) (3 / 2) ∧
    6 * GammaRank (grid 3) = 3 / 2 := by sorry

/-- Theorem 1.4 (i). -/
theorem sInf_real_eq_sInf_nat (k : ℕ) (α : Fin k → Circ) :
    sInf {x : ℝ | ∃ v : Fin k → ℝ, (∀ i, 0 < v i) ∧ Function.Injective v ∧ x = L v α} =
    sInf {x : ℝ | ∃ w : Fin k → ℕ, (∀ i, 0 < w i) ∧ Function.Injective w ∧
      x = L (fun i => (w i : ℝ)) α} := by sorry

/-- The analogue of Theorem 1.4 (i) with the free shift: `a_k` is also the
infimum over distinct real speeds. -/
theorem isGLB_real (k : ℕ) (hk : 1 ≤ k) :
    IsGLB {x : ℝ | ∃ v : Fin k → ℝ, Function.Injective v ∧ x = k * GammaReal v}
      (aConst k) := by sorry

/-- Theorem 1.4 (ii), the bound on the first unit window. The speeds may
repeat. -/
theorem window_lower_bound (k : ℕ) (hk : 1 ≤ k) (v : Fin k → ℝ) (hv : ∀ i, 1 ≤ v i)
    (α : Fin k → Circ) : √2 - 1 ≤ k * L1 v α := by sorry

/-- Theorem 1.4 (ii), sharpness for each even `k`. -/
theorem window_sharp_even (k : ℕ) (hk : 0 < k) (he : Even k) :
    IsGLB (windowValues k) (√2 - 1) := by sorry

/-- Theorem 1.4 (ii), the limit along odd `k = 2 m + 1`. -/
theorem window_odd_tendsto :
    Filter.Tendsto (fun m : ℕ => sInf (windowValues (2 * m + 1))) Filter.atTop
      (nhds (√2 - 1)) := by sorry

/-- Lemma 2.2. The joins with both ends in a window form a forest, and a
window with `n` runners contains at most `(n - 1)₊` joins. -/
theorem joins_forest (k : ℕ) (v : Fin k → ℤ) (hv : Function.Injective v) (α : Fin k → ℝ)
    (b t z : ℝ) (hb : 1 < b) (hbk : b < k) :
    (SimpleGraph.fromRel fun i j =>
      InWindow v α z t i ∧ InWindow v α z t j ∧ IsJoin v α b t i j).IsAcyclic ∧
    {e : Fin k × Fin k | InWindow v α z t e.1 ∧ InWindow v α z t e.2 ∧
      IsJoin v α b t e.1 e.2}.ncard ≤ {i | InWindow v α z t i}.ncard - 1 := by sorry

/-- Proposition 2.3 for one set of speeds, and its strict form for `k ≥ 3`. -/
theorem baseline (V : Finset ℤ) (hV : 2 ≤ V.card) :
    1 ≤ V.card * Gamma V ∧ (3 ≤ V.card → 1 < V.card * Gamma V) := by sorry

/-- Proposition 2.3 for the constants, and the value at `k = 2`. -/
theorem baseline_aConst : aConst 2 = 1 ∧ ∀ k : ℕ, 2 ≤ k → 1 ≤ aConst k := by sorry

end UniformFreeShift
