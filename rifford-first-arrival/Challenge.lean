module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section
noncomputable section
namespace RiffordFirstArrival

/-- `t` is a good time for the speeds `v`: it is positive and every `v_i t` is
at distance at least `1/(k+1)` from the integers. The norm on Mathlib's
`UnitAddCircle = ℝ/ℤ` is the distance to the nearest integer. Runners are
numbered from `0`, so `v 0` is `v₁`. -/
def IsGood {k : ℕ} (v : Fin k → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ ∀ i, 1 / ((k : ℝ) + 1) ≤ ‖((v i * t : ℝ) : UnitAddCircle)‖

/-- Equation (1.1): `τ(v)` is the infimum of `v₁ t` over the good times `t`,
in the extended reals. It is `⊤` if there is no good time. `NeZero k` says
`k ≥ 1`. -/
def tau {k : ℕ} [NeZero k] (v : Fin k → ℝ) : EReal :=
  ⨅ (t : ℝ) (_ : IsGood v t), ((v 0 * t : ℝ) : EReal)

/-- Distinct positive speeds, listed in increasing order. -/
def IsSpeeds {k : ℕ} [NeZero k] (v : Fin k → ℝ) : Prop := 0 < v 0 ∧ StrictMono v

/-- `S_k`, the supremum of `τ` over all `k` distinct positive real speeds. -/
def S (k : ℕ) [NeZero k] : EReal := ⨆ (v : Fin k → ℝ) (_ : IsSpeeds v), tau v

/-- The supremum of `τ` over all `k` distinct positive integer speeds. -/
def SInt (k : ℕ) [NeZero k] : EReal :=
  ⨆ (v : Fin k → ℕ) (_ : IsSpeeds fun i => (v i : ℝ)), tau fun i => (v i : ℝ)

/-- The function `Φ` of (1.3) on the range (1.2). -/
def Phi (ρ : ℝ) : ℝ :=
  if ρ ≤ 725 / 133 then 475 / (11 * ρ)
  else if ρ ≤ 7163 / 1309 then 2527 / 319
  else if ρ ≤ 89167 / 14399 then 89167 / (2057 * ρ)
  else if 85 / 13 < ρ ∧ ρ < 361 / 55 then 49 / ρ
  else 7

/-- The train (2.1) of a runner of speed `v`, in the time variable `s = D t`:
the intervals `((D j - 1) / v, (D j + 1) / v)` for `j ∈ ℤ`. -/
def train (D : ℕ) (v : ℝ) : Set ℝ :=
  {s | ∃ j : ℤ, (D * j - 1) / v < s ∧ s < (D * j + 1) / v}

/-- Bonfioli's eight speeds of Section 6. -/
def bonfioli (j : ℕ) : Fin 8 → ℝ :=
  ![100000, 283329, 369499, 462079, 514224, 642780, 803475, 5785020 * j]

/-- `v₂, …, v_k` is an arithmetic progression. -/
def IsProgression {k : ℕ} [NeZero k] (v : Fin k → ℝ) : Prop :=
  ∃ a d : ℝ, ∀ i : Fin k, i ≠ 0 → v i = a + i * d

/-- `P_k` of Theorem 1.4, the supremum of `τ` over all speeds for which
`v₂, …, v_k` is an arithmetic progression. -/
def P (k : ℕ) [NeZero k] : EReal :=
  ⨆ (v : Fin k → ℝ) (_ : IsSpeeds v) (_ : IsProgression v), tau v

/-- The same supremum over integer speeds. -/
def PInt (k : ℕ) [NeZero k] : EReal :=
  ⨆ (v : Fin k → ℕ) (_ : IsSpeeds fun i => (v i : ℝ))
    (_ : IsProgression fun i => (v i : ℝ)), tau fun i => (v i : ℝ)

/-- `φ(u) = 60 u² (1 - u)³` on `[0, 1]`, and `0` elsewhere. -/
def phi (u : ℝ) : ℝ := if 0 ≤ u ∧ u ≤ 1 then 60 * u ^ 2 * (1 - u) ^ 3 else 0

/-- Equation (1.7): `J_δ(g; y)` is `1/(2δ)` times the integral of `g` over the
`u ∈ [0, 1]` with `|y u - j| < δ` for some integer `j ≥ 1`. -/
def J (δ : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  1 / (2 * δ) * ∫ u in Set.Icc 0 1 ∩ {u : ℝ | ∃ j : ℤ, 1 ≤ j ∧ |y * u - j| < δ}, g u

/-- Section 1.1. If there is a good time, there is a first one, and `τ(v)` is
`v₁` times it. Otherwise `τ(v) = ∞`. -/
theorem tau_eq_min {k : ℕ} [NeZero k] (v : Fin k → ℝ) (hv : 0 < v 0) :
    ((∃ t, IsGood v t) →
      ∃ t, IsLeast {t | IsGood v t} t ∧ tau v = ((v 0 * t : ℝ) : EReal)) ∧
    ((¬ ∃ t, IsGood v t) → tau v = ⊤) := by sorry

/-- Section 1.2, one speed. The value `1/2` is attained by every speed. -/
theorem S_one :
    S 1 = ((1 / 2 : ℝ) : EReal) ∧ SInt 1 = ((1 / 2 : ℝ) : EReal) ∧
    ∀ v : Fin 1 → ℝ, IsSpeeds v → tau v = ((1 / 2 : ℝ) : EReal) := by sorry

/-- Section 1.2, two speeds. -/
theorem S_two :
    S 2 = ((2 / 3 : ℝ) : EReal) ∧ SInt 2 = ((2 / 3 : ℝ) : EReal) ∧
    ∀ v : Fin 2 → ℝ, IsSpeeds v → tau v < ((2 / 3 : ℝ) : EReal) := by sorry

/-- Section 1.2, three speeds. -/
theorem S_three :
    S 3 = ((3 / 4 : ℝ) : EReal) ∧ SInt 3 = ((3 / 4 : ℝ) : EReal) ∧
    ∀ v : Fin 3 → ℝ, IsSpeeds v → tau v < ((3 / 4 : ℝ) : EReal) := by sorry

/-- Section 1.2, four speeds. -/
theorem S_four :
    S 4 = ((31 / 45 : ℝ) : EReal) ∧ SInt 4 = ((31 / 45 : ℝ) : EReal) ∧
    ∀ v : Fin 4 → ℝ, IsSpeeds v → tau v < ((31 / 45 : ℝ) : EReal) := by sorry

/-- Theorem 1.1, the value of `S₅` over real and over integer speeds. It is
not attained. -/
theorem S_five :
    S 5 = ((95 / 66 : ℝ) : EReal) ∧ SInt 5 = ((95 / 66 : ℝ) : EReal) ∧
    ∀ v : Fin 5 → ℝ, IsSpeeds v → tau v < ((95 / 66 : ℝ) : EReal) := by sorry

/-- Theorem 1.1, the range (1.2) of `v₅/v₁` for late vectors. -/
theorem five_late_iff (ρ : ℝ) :
    (∃ v : Fin 5 → ℝ, IsSpeeds v ∧ v 4 / v 0 = ρ ∧ ((5 / 6 : ℝ) : EReal) < tau v) ↔
      5 < ρ ∧ ρ < 1235 / 187 := by sorry

/-- Theorem 1.1, the profile (1.3). For each `ρ` in the range (1.2) the
supremum of `τ(v)` over all `v` with `v₅/v₁ = ρ` is `Φ(ρ)/6`. It is attained
if and only if `ρ ≥ 89167/14399`. -/
theorem five_profile (ρ : ℝ) (h₁ : 5 < ρ) (h₂ : ρ < 1235 / 187) :
    (⨆ (v : Fin 5 → ℝ) (_ : IsSpeeds v ∧ v 4 / v 0 = ρ), tau v) =
      ((Phi ρ / 6 : ℝ) : EReal) ∧
    ((∃ v : Fin 5 → ℝ, IsSpeeds v ∧ v 4 / v 0 = ρ ∧ tau v = ((Phi ρ / 6 : ℝ) : EReal)) ↔
      89167 / 14399 ≤ ρ) := by sorry

/-- Proposition 3.1. A late vector of five speeds has `v₂/v₁ < 17/5`. In terms
of trains, with `v₁ = 1` and `D = 6`: those of `17/5 ≤ a < b < c < e` do not
cover `[1, 5]`. -/
theorem five_second_ratio :
    (∀ v : Fin 5 → ℝ, IsSpeeds v → ((5 / 6 : ℝ) : EReal) < tau v →
      v 1 / v 0 < 17 / 5) ∧
    ∀ a b c e : ℝ, 17 / 5 ≤ a → a < b → b < c → c < e →
      ¬ Set.Icc 1 5 ⊆ train 6 a ∪ train 6 b ∪ train 6 c ∪ train 6 e := by sorry

/-- Theorem 1.2, only the lower bound, over real and over integer speeds. -/
theorem S_six_ge :
    ((55 / 42 : ℝ) : EReal) ≤ S 6 ∧ ((55 / 42 : ℝ) : EReal) ≤ SInt 6 := by sorry

/-- Theorem 1.3, only the lower bounds: for `S₇`, and for the supremum over
integer speeds with `v₇/v₁ ≤ 32`. -/
theorem S_seven_ge :
    ((26433 / 17672 : ℝ) : EReal) ≤ S 7 ∧
    ((26433 / 17672 : ℝ) : EReal) ≤
      ⨆ (v : Fin 7 → ℕ) (_ : IsSpeeds fun i => (v i : ℝ))
        (_ : (v 6 : ℝ) / v 0 ≤ 32), tau fun i => (v i : ℝ) := by sorry

/-- Section 6, the row `k = 9` of the table: the exact first arrival, and the
lower bound for `S₉` over real and over integer speeds. -/
theorem S_nine_ge :
    tau (![2000, 4596, 5642, 6479, 8056, 10239, 12308, 15043, 18006] : Fin 9 → ℝ) =
      ((5050 / 3077 : ℝ) : EReal) ∧
    ((5050 / 3077 : ℝ) : EReal) ≤ S 9 ∧ ((5050 / 3077 : ℝ) : EReal) ≤ SInt 9 := by sorry

/-- Section 6, Bonfioli's family for `k = 8`. All its members are late, the
ratio `v₈/v₁` is unbounded, and `τ = 328000/289251` for `j = 1`. -/
theorem bonfioli_family :
    (∀ j : ℕ, 1 ≤ j → IsSpeeds (bonfioli j) ∧ ((8 / 9 : ℝ) : EReal) < tau (bonfioli j)) ∧
    Filter.Tendsto (fun j => bonfioli j 7 / bonfioli j 0) Filter.atTop Filter.atTop ∧
    tau (bonfioli 1) = ((328000 / 289251 : ℝ) : EReal) := by sorry

/-- Theorem 1.4, the bound (1.5). -/
theorem ap_barrier {k : ℕ} [NeZero k] (hk : 10 ≤ k) (v : Fin k → ℝ) (hv : IsSpeeds v)
    (hp : IsProgression v) :
    tau v ≤ ((min ((k : ℝ) / (k + 1)) (1 / 2 + 5 / k) : ℝ) : EReal) := by sorry

/-- Theorem 1.4, the supremum `P_k` over real and over integer speeds. The
lower bound holds for every `k ≥ 1`. The limits are along `k = n + 1`. -/
theorem ap_supremum :
    (∀ (k : ℕ) [NeZero k], (((k : ℝ) / (2 * (k + 1)) : ℝ) : EReal) < P k ∧
      (((k : ℝ) / (2 * (k + 1)) : ℝ) : EReal) < PInt k) ∧
    Filter.Tendsto (fun n : ℕ => P (n + 1)) Filter.atTop (nhds ((1 / 2 : ℝ) : EReal)) ∧
    Filter.Tendsto (fun n : ℕ => PInt (n + 1)) Filter.atTop
      (nhds ((1 / 2 : ℝ) : EReal)) := by sorry

/-- Theorem 1.5, with the parameters (1.6). -/
theorem dispersion {k m : ℕ} [NeZero k] (hk : 7 ≤ k) (hm : m ≤ k / 2)
    {δ η H R Θ : ℝ} (hδ : δ = 1 / ((k : ℝ) + 1)) (hη : η = 1 - 2 * m * δ) (hH : H = 10 / δ)
    (hR : R = 8 * H ^ 2 / max δ (η ^ 2 / 16))
    (hΘ : Θ = min ((40 * δ ^ 2) ^ (1 / 3 : ℝ)) (32 * δ / η))
    (v : Fin k → ℝ) (hv : IsSpeeds v)
    (hwin : ∀ a : ℝ, 0 < a → (Finset.univ.filter fun i =>
      (1 - δ) * v 0 / Θ < v i ∧ a ≤ v i ∧ v i ≤ R ^ 2 * a).card ≤ m) :
    tau v < (Θ : EReal) := by sorry

/-- Corollary 1.6 (i). -/
theorem late_majority {k : ℕ} [NeZero k] (hk : 7 ≤ k) {δ : ℝ} (hδ : δ = 1 / ((k : ℝ) + 1))
    (v : Fin k → ℝ) (hv : IsSpeeds v)
    (h : (((40 * δ ^ 2) ^ (1 / 3 : ℝ) : ℝ) : EReal) ≤ tau v) :
    ∃ a : ℝ, 0 < a ∧ (k : ℝ) / 2 < (Finset.univ.filter fun i =>
      (1 - δ) * (40 * δ ^ 2) ^ (-(1 / 3) : ℝ) * v 0 < v i ∧
        a ≤ v i ∧ v i ≤ 640000 * ((k : ℝ) + 1) ^ 6 * a).card := by sorry

/-- Corollary 1.6 (ii). -/
theorem early_of_dispersed (c : ℝ) (hc : 0 < c) (hc' : c < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) [NeZero k], 7 ≤ k → ∀ v : Fin k → ℝ, IsSpeeds v →
      (∀ a : ℝ, 0 < a → ((Finset.univ.filter fun i =>
        a ≤ v i ∧ v i ≤ C * ((k : ℝ) + 1) ^ 4 * a).card : ℝ) ≤ c * k) →
      tau v < ((32 / ((1 - 2 * c) * ((k : ℝ) + 1)) : ℝ) : EReal) := by sorry

/-- Theorem 1.7. In (ii), `g` is a probability density on `[0, 1]`. -/
theorem individual_train_barrier :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 → (∀ y, 0 < y → J δ phi y ≤ 1) ∧
      ∫ u in (0 : ℝ)..δ / (10 * δ ^ 2) ^ (1 / 3 : ℝ), phi u ≤ 2 * δ) ∧
    ∀ (δ Θ : ℝ) (g : ℝ → ℝ), 0 < δ → δ < 1 / 2560 → 0 < Θ →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u) → MeasureTheory.IntegrableOn g (Set.Icc 0 1) →
      ∫ u in (0 : ℝ)..1, g u = 1 → (∀ y, 0 < y → J δ g y ≤ 1) →
      ∫ u in (0 : ℝ)..min 1 (δ / Θ), g u ≤ 2 * δ →
      (δ ^ 2 / 320) ^ (1 / 3 : ℝ) < Θ := by sorry

/-- Theorem 1.8. Since runners are numbered from `0`, `v j` with `j + 1 = k - m`
is `v_{k-m}`. The supremum is over real speeds, then over integer speeds. It is
not attained. -/
theorem outliers {k m : ℕ} [NeZero k] (hk : 3 ≤ k) (hm : 1 ≤ m) (hmk : m < k)
    {B : ℝ} (hB : B = (1 + 2 / (k : ℝ)) ^ m) (hB' : B ≤ 2 + 1 / k)
    (j : Fin k) (hj : (j : ℕ) + 1 = k - m) :
    (⨆ (v : Fin k → ℝ) (_ : IsSpeeds v) (_ : v j ≤ k / B * v 0),
      tau v) = ((B / (k + 1) : ℝ) : EReal) ∧
    (⨆ (v : Fin k → ℕ) (_ : IsSpeeds fun i => (v i : ℝ))
      (_ : (v j : ℝ) ≤ k / B * v 0),
      tau fun i => (v i : ℝ)) = ((B / (k + 1) : ℝ) : EReal) ∧
    ∀ v : Fin k → ℝ, IsSpeeds v → v j ≤ k / B * v 0 →
      tau v < ((B / (k + 1) : ℝ) : EReal) := by sorry

/-- Theorem 4.8. The runners have starting points `β i`, which are zero for
the speeds below `Q²`. -/
theorem shifted_concentration {k M r : ℕ} [NeZero k] (hk : 3 ≤ k) (hM : M ≤ k / 2)
    {h Q Θ : ℝ} (hh : h = (k : ℝ) + 1 - 2 * M) (hr : r = ⌈6 * k / h⌉₊)
    (hQ : Q = 2 * ((k : ℝ) + 1) * r ^ 2) (hΘ : Θ = 2 / (h + 3))
    (v β : Fin k → ℝ) (hv₀ : v 0 = 1) (hv : StrictMono v)
    (hβ : ∀ i, v i < Q ^ 2 → β i = 0)
    (hwin : ∀ b : ℝ, 1 ≤ b →
      (Finset.univ.filter fun i => b ≤ v i ∧ v i ≤ Q ^ 4 * b).card ≤ M) :
    ∃ t : ℝ, 0 < t ∧ t < Θ ∧
      ∀ i, 1 / ((k : ℝ) + 1) ≤ ‖((v i * t + β i : ℝ) : UnitAddCircle)‖ := by sorry

/-- Proposition 5.2 with `k = n + 1`, so that `v (Fin.last n)` is `v_k`. If
`S_{k-1} = ∞`, the bound is trivial. -/
theorem merging {n : ℕ} [NeZero n] (v : Fin (n + 1) → ℝ) (hv : IsSpeeds v)
    (h : (((n : ℝ) + 1) * (n + 2) / 2) ^ n * v 0 ≤ v (Fin.last n)) :
    tau v ≤ S n + ((1 / (((n : ℝ) + 1) * (n + 2)) : ℝ) : EReal) := by sorry

end RiffordFirstArrival
