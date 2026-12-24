module
public import Paper2UniformShift
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The definitions below repeat those of `Challenge.lean`. Each theorem is
deduced from the library `Paper2UniformShift`, whose definitions of the free
shift, `Γ`, `a_k`, `L` and `L₁` agree with these up to notation. -/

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

private theorem margin : 1 + 1 / 2 * (10 : ℝ) ^ (-600 : ℤ) = 1 + 1 / (2 * 10 ^ 600) := by
  rw [zpow_neg, one_div_mul_eq_div, div_eq_mul_inv, one_div, mul_inv, mul_comm]
  norm_cast

private theorem image_eq_ap {G : Type*} [AddCommGroup G] [DecidableEq G] (f : ℤ → G) (a d : G)
    (h : ∀ i, f i = a + i • d) :
    ((({0, 1, 2, 3, 4, 5} : Finset ℤ).image f : Finset G) : Set G) =
      {a, a + d, a + 2 • d, a + 3 • d, a + 4 • d, a + 5 • d} := by
  have e (n : ℕ) : f n = a + n • d := by rw [h, natCast_zsmul]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_smul, add_zero, one_smul]
    at e0 e1 e2 e3 e4 e5
  simp only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, e0, e1, e2, e3, e4, e5]

private theorem exists_lift {k : ℕ} (α : Fin k → Circ) :
    ∃ β : Fin k → ℝ, α = fun i => (β i : Circ) := by
  choose β h using fun i => QuotientAddGroup.mk_surjective (α i)
  exact ⟨β, funext fun i => (h i).symm⟩

private theorem windowValues_eq (k : ℕ) : windowValues k =
    {x : ℝ | ∃ v α : Fin k → ℝ, Function.Injective v ∧ (∀ i, 1 ≤ v i) ∧
      x = (k : ℝ) * Paper2.L1 v α} := by
  ext x
  constructor
  · rintro ⟨v, α, h1, h2, h3⟩
    obtain ⟨β, rfl⟩ := exists_lift α
    exact ⟨v, β, h1, h2, h3⟩
  · rintro ⟨v, α, h1, h2, h3⟩
    exact ⟨v, fun i => (α i : Circ), h1, h2, h3⟩

/-- The joins with both ends in `S` are fewer than the elements of `S`. -/
private theorem joins_lt {k : ℕ} {v : Fin k → ℤ} (hv : Function.Injective v) {α : Fin k → ℝ}
    {b t z : ℝ} (hb : 1 < b) (hbk : b < k) (S : Finset (Fin k)) (hS : S.Nonempty)
    (hw : ∀ i ∈ S, InWindow v α z t i) (E : Finset (Fin k × Fin k))
    (hE : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S) (hj : ∀ e ∈ E, IsJoin v α b t e.1 e.2) :
    E.card + 1 ≤ S.card := by
  have hk1 : (1 : ℝ) < k := hb.trans hbk
  have hk0 : (0 : ℝ) < k := one_pos.trans hk1
  have hk2 : (2 : ℝ) ≤ k := by
    have : 1 < k := by exact_mod_cast hk1
    exact_mod_cast this
  have hl : (1 : ℝ) / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk2
  have hlb : (1 : ℝ) / k < b / k := div_lt_div_of_pos_right hb hk0
  have hdiff : ∀ e ∈ E, Int.fract (α e.2 + v e.2 * t - z) - Int.fract (α e.1 + v e.1 * t - z) =
      gap v α e.1 e.2 t := by
    intro e he
    obtain ⟨h0, h1, -⟩ := hj e he
    have w1 := hw _ (hE e he).1
    have w2 := hw _ (hE e he).2
    change Int.fract _ < _ at w1 w2
    change 0 < Int.fract _ at h0
    change Int.fract _ < _ at h1
    change _ = Int.fract _
    have p1 := Int.fract_nonneg (α e.1 + v e.1 * t - z)
    have p2 := Int.fract_nonneg (α e.2 + v e.2 * t - z)
    have q1 := Int.floor_add_fract (α e.1 + v e.1 * t - z)
    have q2 := Int.floor_add_fract (α e.2 + v e.2 * t - z)
    have q3 := Int.floor_add_fract (α e.2 + v e.2 * t - (α e.1 + v e.1 * t))
    set n : ℤ := ⌊α e.2 + v e.2 * t - (α e.1 + v e.1 * t)⌋ - ⌊α e.2 + v e.2 * t - z⌋ +
      ⌊α e.1 + v e.1 * t - z⌋ with hn
    have hn' : Int.fract (α e.2 + v e.2 * t - z) - Int.fract (α e.1 + v e.1 * t - z) =
        Int.fract (α e.2 + v e.2 * t - (α e.1 + v e.1 * t)) + n := by
      rw [hn]; push_cast; linarith
    have n1 : (n : ℝ) < 1 := by linarith
    have n2 : (-1 : ℝ) < n := by linarith
    have n3 : n = 0 := by
      have : n < 1 := by exact_mod_cast n1
      have : -1 < n := by exact_mod_cast n2
      omega
    rw [hn', n3]; simp
  refine Paper2.forest_lemma (α := α) (t := t) hv (b := b / k) ((div_lt_one hk0).2 hbk) S hS
    (fun i => z + Int.fract (α i + v i * t - z)) (fun i _ => ⟨-⌊α i + v i * t - z⌋, ?_⟩) ?_ E hE ?_ ?_
  · have := Int.floor_add_fract (α i + v i * t - z)
    simp only [Paper2.pos]; push_cast; linarith
  · intro i hi j hj
    have w1 := hw i hi
    have w2 := hw j hj
    change Int.fract _ < _ at w1 w2
    have p1 := Int.fract_nonneg (α i + v i * t - z)
    have p2 := Int.fract_nonneg (α j + v j * t - z)
    rw [abs_lt]; constructor <;> linarith
  · intro e he
    have := hdiff e he
    have := (hj e he).1
    change z + _ < z + _
    linarith
  · intro e he
    have h : z + Int.fract (α e.2 + v e.2 * t - z) - (z + Int.fract (α e.1 + v e.1 * t - z)) =
        gap v α e.1 e.2 t := by rw [← hdiff e he]; ring
    change Paper2.Succ v α e.1 e.2 (t + (b / k - (z + Int.fract (α e.2 + v e.2 * t - z) -
      (z + Int.fract (α e.1 + v e.1 * t - z)))) / (v e.2 - v e.1))
    rw [h]
    exact (hj e he).2.2.2

theorem uniform_separation (k : ℕ) (hk : 3 ≤ k) :
    1 + 1 / 2 * (10 : ℝ) ^ (-600 : ℤ) ≤ aConst k := by
  rw [margin]
  exact Paper2.uniform_separation hk

theorem one_lt_iInf_aConst : 1 < ⨅ k : {k : ℕ // 3 ≤ k}, aConst k := by
  exact Paper2.one_lt_iInf_aConst

theorem exists_large_gap (k : ℕ) (hk : 3 ≤ k) (v : Fin k → ℤ) (hv : Function.Injective v)
    (α : Fin k → ℝ) :
    ∃ i j t, IsNext v α i j t ∧ (2 + (10 : ℝ) ^ (-600 : ℤ)) / k < gap v α i j t := by
  obtain ⟨i, j, t, h1, h2, h3⟩ := Paper2.exists_large_gap hv hk α
  refine ⟨i, j, t, ⟨h1, h2⟩, lt_of_eq_of_lt ?_ h3⟩
  rw [zpow_neg, one_div]
  norm_cast

theorem uniform_separation_rank (r : ℕ) (V : Finset (Fin r → ℤ)) (hV : 3 ≤ V.card) :
    1 + 1 / 2 * (10 : ℝ) ^ (-600 : ℤ) ≤ V.card * GammaRank V := by
  rw [margin]
  exact Paper2.uniform_separation_rank V hV

theorem uniform_separation_real (k : ℕ) (hk : 3 ≤ k) (v : Fin k → ℝ)
    (hv : Function.Injective v) :
    1 + 1 / 2 * (10 : ℝ) ^ (-600 : ℤ) ≤ k * GammaReal v := by
  rw [margin]
  exact Paper2.uniform_separation_real hk hv

theorem isGLB_rank (k : ℕ) (hk : 1 ≤ k) :
    IsGLB {x : ℝ | ∃ (r : ℕ) (V : Finset (Fin r → ℤ)), V.card = k ∧ x = k * GammaRank V}
      (aConst k) := by
  exact Paper2.isGLB_rank hk

theorem shifted_lower_bound (V : Finset ℤ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v)
    (α : V → Circ) :
    aConst V.card - V.card * ((V.max' hV : ℝ) - V.min' hV) /
        (4 * (((V.min' hV : ℝ) + V.max' hV) / 2)) ≤
      V.card * ⨆ t : Circ, ⨅ v : V, ‖α v + v.1 • t‖ := by
  have h := Paper2.shifted_lower_bound V hV hpos α
  push_cast at h
  exact h

theorem grid_lower :
    (∀ n : ℕ, 2 ≤ n → 1 + (n : ℝ) / (4 * (n - 1)) ≤ 2 * n * GammaRank (grid n)) ∧
    4 * GammaRank (grid 2) = 3 / 2 := by
  exact ⟨fun n hn => Paper2.grid_lower hn, Paper2.grid22⟩

theorem aConst_six_eq :
    aConst 6 = 48 / 35 ∧
    ∀ V : Finset ℤ, V.card = 6 → (6 * Gamma V = 48 / 35 ↔ IsSixAP (V : Set ℤ)) := by
  refine ⟨Paper2.aConst_six_eq, fun V hV => (Paper2.six_eq_iff hV).trans ?_⟩
  constructor
  · rintro ⟨a, d, hd, h⟩
    refine ⟨a, d, hd, ?_⟩
    rw [h]
    exact image_eq_ap _ a d fun i => by simp [mul_comm]
  · rintro ⟨a, d, hd, h⟩
    refine ⟨a, d, hd, Finset.coe_injective ?_⟩
    rw [h]
    exact (image_eq_ap _ a d fun i => by simp [mul_comm]).symm

theorem six_rank (r : ℕ) (V : Finset (Fin r → ℤ)) (hV : V.card = 6) :
    48 / 35 ≤ 6 * GammaRank V ∧
    (6 * GammaRank V = 48 / 35 ↔ IsSixAP (V : Set (Fin r → ℤ))) := by
  refine ⟨Paper2.six_le_rank hV, (Paper2.six_eq_iff_rank hV).trans ?_⟩
  constructor
  · rintro ⟨a, d, hd, h⟩
    refine ⟨a, d, hd, ?_⟩
    rw [h]
    exact image_eq_ap _ a d fun _ => rfl
  · rintro ⟨a, d, hd, h⟩
    refine ⟨a, d, hd, Finset.coe_injective ?_⟩
    rw [h]
    exact (image_eq_ap _ a d fun _ => rfl).symm

theorem six_real (v : Fin 6 → ℝ) (hv : Function.Injective v) :
    48 / 35 ≤ 6 * GammaReal v ∧
    (6 * GammaReal v = 48 / 35 ↔ IsSixAP (Set.range v)) := by
  refine ⟨Paper2.six_le_real hv, (Paper2.six_eq_iff_real hv).trans ?_⟩
  have e : ((Finset.univ.image v : Finset ℝ) : Set ℝ) = Set.range v := by simp
  constructor
  · rintro ⟨a, d, hd, h⟩
    refine ⟨a, d, hd, ?_⟩
    rw [← e, h]
    exact image_eq_ap _ a d fun i => by simp
  · rintro ⟨a, d, hd, h⟩
    refine ⟨a, d, hd, Finset.coe_injective ?_⟩
    rw [e, h]
    exact (image_eq_ap _ a d fun i => by simp).symm

theorem six_lt_iff (V : Finset ℤ) (hV : V.card = 6) :
    6 * Gamma V < 24 / 17 ↔
      IsCopy {0, 1, 2, 3, 4, 5} V ∨ IsCopy {0, 1, 2, 4, 5, 6} V ∨
      IsCopy {0, 1, 2, 3, 4, 6} V ∨ IsCopy {0, 1, 2, 3, 4, 7} V := by
  exact Paper2.six_lt_iff hV

theorem six_values :
    6 * Gamma {0, 1, 2, 3, 4, 5} = 48 / 35 ∧
    6 * Gamma {0, 1, 2, 4, 5, 6} = 18 / 13 ∧
    6 * Gamma {0, 1, 2, 3, 4, 6} = 7 / 5 ∧
    6 * Gamma {0, 1, 2, 3, 4, 7} = 7 / 5 ∧
    6 * Gamma {0, 1, 2, 5, 6, 7} = 24 / 17 ∧
    ∀ P V : Finset ℤ, IsCopy P V → Gamma V = Gamma P := by
  refine ⟨Paper2.six_012345, Paper2.six_012456, Paper2.six_012346, Paper2.six_012347,
    Paper2.six_012567, ?_⟩
  rintro P V ⟨a, b, hb, rfl⟩
  exact Paper2.Gamma_image P a hb

theorem noncollinear_minima :
    IsLeast (offLineValues 3) (3 / 2) ∧
    IsLeast (offLineValues 4) (3 / 2) ∧
    IsLeast (offLineValues 5) (25 / 16) ∧
    IsLeast (offLineValues 6) (3 / 2) ∧
    6 * GammaRank (grid 3) = 3 / 2 := by
  exact ⟨Paper2.isLeast_noncollinear_three, Paper2.isLeast_noncollinear_four,
    Paper2.isLeast_noncollinear_five, Paper2.isLeast_noncollinear_six, Paper2.grid23⟩

theorem sInf_real_eq_sInf_nat (k : ℕ) (α : Fin k → Circ) :
    sInf {x : ℝ | ∃ v : Fin k → ℝ, (∀ i, 0 < v i) ∧ Function.Injective v ∧ x = L v α} =
    sInf {x : ℝ | ∃ w : Fin k → ℕ, (∀ i, 0 < w i) ∧ Function.Injective w ∧
      x = L (fun i => (w i : ℝ)) α} := by
  exact Paper2.sInf_real_eq_sInf_nat α

theorem isGLB_real (k : ℕ) (hk : 1 ≤ k) :
    IsGLB {x : ℝ | ∃ v : Fin k → ℝ, Function.Injective v ∧ x = k * GammaReal v}
      (aConst k) := by
  exact Paper2.isGLB_real hk

theorem window_lower_bound (k : ℕ) (hk : 1 ≤ k) (v : Fin k → ℝ) (hv : ∀ i, 1 ≤ v i)
    (α : Fin k → Circ) : √2 - 1 ≤ k * L1 v α := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨β, rfl⟩ := exists_lift α
  have h := Paper2.window_lower_bound v β hv
  rw [Fintype.card_fin] at h
  exact h

theorem window_sharp_even (k : ℕ) (hk : 0 < k) (he : Even k) :
    IsGLB (windowValues k) (√2 - 1) := by
  obtain ⟨m, rfl⟩ := he
  rw [← two_mul, windowValues_eq]
  exact Paper2.window_sharp_even (by omega)

theorem window_odd_tendsto :
    Filter.Tendsto (fun m : ℕ => sInf (windowValues (2 * m + 1))) Filter.atTop
      (nhds (√2 - 1)) := by
  simp only [windowValues_eq]
  exact Paper2.window_odd_tendsto

theorem joins_forest (k : ℕ) (v : Fin k → ℤ) (hv : Function.Injective v) (α : Fin k → ℝ)
    (b t z : ℝ) (hb : 1 < b) (hbk : b < k) :
    (SimpleGraph.fromRel fun i j =>
      InWindow v α z t i ∧ InWindow v α z t j ∧ IsJoin v α b t i j).IsAcyclic ∧
    {e : Fin k × Fin k | InWindow v α z t e.1 ∧ InWindow v α z t e.2 ∧
      IsJoin v α b t e.1 e.2}.ncard ≤ {i | InWindow v α z t i}.ncard - 1 := by
  classical
  constructor
  · intro p c hc
    let S := c.support.toFinset
    let E := (S ×ˢ S).filter fun e => IsJoin v α b t e.1 e.2
    have hadj := fun {i j : Fin k} (h : s(i, j) ∈ c.edges) => c.adj_of_mem_edges h
    have hS : ∀ i ∈ S, InWindow v α z t i := by
      intro i hi
      obtain ⟨e, he, hie⟩ := (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil
        hc.not_nil).1 (List.mem_toFinset.1 hi)
      obtain ⟨j, rfl⟩ := hie
      rcases (hadj he).2 with h | h
      · exact h.1
      · exact h.2.1
    have h1 := joins_lt hv hb hbk S ⟨p, by simp [S]⟩ hS E
      (fun e he => Finset.mem_product.1 (Finset.mem_filter.1 he).1)
      (fun e he => (Finset.mem_filter.1 he).2)
    have h2 : c.edges.toFinset ⊆ E.image Sym2.mk.uncurry := by
      intro e he
      rw [List.mem_toFinset] at he
      induction e using Sym2.ind with
      | _ i j =>
      have hi : i ∈ S := List.mem_toFinset.2 (c.fst_mem_support_of_mem_edges he)
      have hj : j ∈ S := List.mem_toFinset.2 (c.snd_mem_support_of_mem_edges he)
      rw [Finset.mem_image]
      rcases (hadj he).2 with h | h
      · exact ⟨(i, j), by simp [E, hi, hj, h.2.2], rfl⟩
      · exact ⟨(j, i), by simp [E, hi, hj, h.2.2], Sym2.eq_swap⟩
    have h3 : c.edges.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges]
    have h4 : S.card ≤ c.length := by
      have : S = c.support.tail.toFinset := by
        ext i
        simp only [S, List.mem_toFinset]
        exact ⟨fun h => (SimpleGraph.Walk.mem_support_iff c).1 h |>.elim
          (fun h => h ▸ SimpleGraph.Walk.end_mem_tail_support hc.not_nil) id, List.mem_of_mem_tail⟩
      rw [this]
      refine (List.toFinset_card_le _).trans ?_
      simp
    have h5 := (Finset.card_le_card h2).trans Finset.card_image_le
    omega
  · let W := Finset.univ.filter fun i => InWindow v α z t i
    let E := Finset.univ.filter fun e : Fin k × Fin k =>
      InWindow v α z t e.1 ∧ InWindow v α z t e.2 ∧ IsJoin v α b t e.1 e.2
    have eW : {i | InWindow v α z t i} = (W : Set (Fin k)) := by ext; simp [W]
    have eE : {e : Fin k × Fin k | InWindow v α z t e.1 ∧ InWindow v α z t e.2 ∧
        IsJoin v α b t e.1 e.2} = (E : Set (Fin k × Fin k)) := by ext; simp [E]
    rw [eW, eE, Set.ncard_coe_finset, Set.ncard_coe_finset]
    rcases E.eq_empty_or_nonempty with h | ⟨e, he⟩
    · simp [h]
    · have h1 := joins_lt hv hb hbk W ⟨e.1, by simpa [W] using (Finset.mem_filter.1 he).2.1⟩
        (fun i hi => (Finset.mem_filter.1 hi).2) E
        (fun e he => by have := (Finset.mem_filter.1 he).2; simp [W, this.1, this.2.1])
        (fun e he => (Finset.mem_filter.1 he).2.2.2)
      omega

theorem baseline (V : Finset ℤ) (hV : 2 ≤ V.card) :
    1 ≤ V.card * Gamma V ∧ (3 ≤ V.card → 1 < V.card * Gamma V) := by
  exact ⟨Paper2.one_le_card_mul_Gamma V hV, Paper2.one_lt_card_mul_Gamma V⟩

theorem baseline_aConst : aConst 2 = 1 ∧ ∀ k : ℕ, 2 ≤ k → 1 ≤ aConst k := by
  exact ⟨Paper2.aConst_two, fun _ => Paper2.one_le_aConst⟩

end UniformFreeShift
