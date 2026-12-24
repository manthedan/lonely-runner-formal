module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The discrete cube: characters, coordinate flips and the number operator

Paper 1 is `paper/fourier-degree-theta-m-over-log-m/manuscript.tex`. The cube is `ι → ℤˣ`, that is
`{-1, 1}^ι`, and expectations are uniform averages `𝔼 σ, f σ`.

`sum_sq_mul_le` is the inequality behind the square case of Theorem 1.2: for *every* function `f`
on the cube and every set `G` of coordinates with sum `S = ∑_{i ∈ G} σᵢ`,
`E[S² f²] ≤ 2|G| E[f²] + 4(|G| - 1) ∑_{i ∈ G} E[(Lᵢ f)²]`,
where `Lᵢ f` is the part of `f` that depends on `σᵢ`.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open Finset
open scoped BigOperators

variable {ι : Type*}

/-- The value `±1` of the sign `σᵢ` as a real number. -/
def sgn (i : ι) (σ : ι → ℤˣ) : ℝ := ((σ i : ℤ) : ℝ)

/-- The character `χ_I(σ) = ∏_{i ∈ I} σᵢ`. -/
def chi (I : Finset ι) (σ : ι → ℤˣ) : ℝ := ∏ i ∈ I, sgn i σ

theorem sgn_mul_self (i : ι) (σ : ι → ℤˣ) : sgn i σ * sgn i σ = 1 := by
  have h := Int.units_coe_mul_self (σ i)
  unfold sgn
  exact_mod_cast h

theorem sgn_sq (i : ι) (σ : ι → ℤˣ) : sgn i σ ^ 2 = 1 := by rw [sq, sgn_mul_self]

theorem abs_sgn (i : ι) (σ : ι → ℤˣ) : |sgn i σ| = 1 := by
  rcases sq_eq_one_iff.mp (sgn_sq i σ) with h | h <;> simp [h]

theorem chi_empty (σ : ι → ℤˣ) : chi ∅ σ = 1 := by simp [chi]

variable [DecidableEq ι]

/-- The configuration with the `i`th sign reversed. -/
def flip (i : ι) (σ : ι → ℤˣ) : ι → ℤˣ := Function.update σ i (-σ i)

theorem flip_flip (i : ι) (σ : ι → ℤˣ) : flip i (flip i σ) = σ := by simp [flip]

theorem sgn_flip_self (i : ι) (σ : ι → ℤˣ) : sgn i (flip i σ) = -sgn i σ := by
  simp [sgn, flip]

theorem sgn_flip_of_ne {i k : ι} (h : k ≠ i) (σ : ι → ℤˣ) : sgn k (flip i σ) = sgn k σ := by
  simp [sgn, flip, h]

theorem chi_flip_of_mem {i : ι} {I : Finset ι} (h : i ∈ I) (σ : ι → ℤˣ) :
    chi I (flip i σ) = -chi I σ := by
  rw [chi, chi, ← Finset.mul_prod_erase _ _ h, ← Finset.mul_prod_erase _ _ h, sgn_flip_self,
    Finset.prod_congr rfl fun k hk => sgn_flip_of_ne (Finset.ne_of_mem_erase hk) σ, neg_mul]

theorem chi_flip_of_notMem {i : ι} {I : Finset ι} (h : i ∉ I) (σ : ι → ℤˣ) :
    chi I (flip i σ) = chi I σ :=
  Finset.prod_congr rfl fun k hk => sgn_flip_of_ne (fun e : k = i => h (e ▸ hk)) σ

/-- `Lᵢ f = (f - f ∘ flipᵢ) / 2`, the sum of the terms of the multilinear expansion of `f` whose
monomial contains `σᵢ`. -/
def Lap (i : ι) (f : (ι → ℤˣ) → ℝ) (σ : ι → ℤˣ) : ℝ := (f σ - f (flip i σ)) / 2

theorem Lap_flip (i : ι) (f : (ι → ℤˣ) → ℝ) (σ : ι → ℤˣ) : Lap i f (flip i σ) = -Lap i f σ := by
  rw [Lap, Lap, flip_flip]; ring

theorem Lap_chi (i : ι) (I : Finset ι) (σ : ι → ℤˣ) :
    Lap i (chi I) σ = if i ∈ I then chi I σ else 0 := by
  split_ifs with h
  · rw [Lap, chi_flip_of_mem h]; ring
  · rw [Lap, chi_flip_of_notMem h]; ring

variable [Fintype ι]

theorem sum_flip (i : ι) (g : (ι → ℤˣ) → ℝ) : ∑ σ, g (flip i σ) = ∑ σ, g σ :=
  Fintype.sum_equiv ⟨flip i, flip i, flip_flip i, flip_flip i⟩ _ _ fun _ => rfl

/-- A function that changes sign under a flip has sum zero. -/
theorem sum_eq_zero_of_flip (i : ι) {g : (ι → ℤˣ) → ℝ} (h : ∀ σ, g (flip i σ) = -g σ) :
    ∑ σ, g σ = 0 := by
  have := sum_flip i g
  simp only [h, Finset.sum_neg_distrib] at this
  linarith

theorem sum_Lap_mul_self (i : ι) (f : (ι → ℤˣ) → ℝ) :
    ∑ σ, Lap i f σ * f σ = ∑ σ, Lap i f σ ^ 2 := by
  have h : ∑ σ, (Lap i f σ * f σ + Lap i f σ * f (flip i σ)) = 0 :=
    sum_eq_zero_of_flip i fun σ => by rw [Lap_flip, flip_flip]; ring
  rw [Finset.sum_add_distrib] at h
  have h2 : ∑ σ, Lap i f σ ^ 2 =
      (∑ σ, Lap i f σ * f σ - ∑ σ, Lap i f σ * f (flip i σ)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by simp only [Lap]; ring
  linarith

/-- Integration by parts in the sign `σᵢ`, for `S = ∑_{k ∈ G} σₖ` with `i ∈ G`. -/
theorem sum_sgn_mul (G : Finset ι) {i : ι} (hi : i ∈ G) (f : (ι → ℤˣ) → ℝ) :
    ∑ σ, sgn i σ * (∑ k ∈ G, sgn k σ) * f σ ^ 2 = ∑ σ, f σ ^ 2 +
      2 * ∑ σ, (∑ k ∈ G, sgn k σ) * f σ * (sgn i σ * Lap i f σ) - 2 * ∑ σ, Lap i f σ ^ 2 := by
  set R : (ι → ℤˣ) → ℝ := fun σ => ∑ k ∈ G.erase i, sgn k σ with hR
  have hS (σ : ι → ℤˣ) : ∑ k ∈ G, sgn k σ = sgn i σ + R σ := (Finset.add_sum_erase _ _ hi).symm
  have hRf (σ : ι → ℤˣ) : R (flip i σ) = R σ :=
    Finset.sum_congr rfl fun k hk => sgn_flip_of_ne (Finset.ne_of_mem_erase hk) σ
  -- the part of `f²` that is odd in `σᵢ` is `2 (Lᵢ f) (f - Lᵢ f)`
  have h0 : ∑ σ, sgn i σ * R σ * (f σ ^ 2 - 2 * (Lap i f σ * f σ) + 2 * Lap i f σ ^ 2) = 0 := by
    refine sum_eq_zero_of_flip i fun σ => ?_
    rw [sgn_flip_self, hRf, Lap_flip]
    simp only [Lap]; ring
  have h1 : ∑ σ, sgn i σ * R σ * Lap i f σ ^ 2 = 0 :=
    sum_eq_zero_of_flip i fun σ => by rw [sgn_flip_self, hRf, Lap_flip]; ring
  rw [← sum_Lap_mul_self]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have h2 : ∑ σ, (sgn i σ * R σ * (f σ ^ 2 - 2 * (Lap i f σ * f σ) + 2 * Lap i f σ ^ 2)
      - 2 * (sgn i σ * R σ * Lap i f σ ^ 2)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, h1]; ring
  rw [← h2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, hS]
  linear_combination (f σ ^ 2 - 2 * (Lap i f σ * f σ)) * sgn_mul_self i σ

/-- The exact identity `E[S² f²] = |G| E[f²] + 2 E[S f · Af] - 2 ∑ E[(Lᵢ f)²]`, where
`Af = ∑_{i ∈ G} σᵢ Lᵢ f` lowers the degree by one. Stated for sums over the cube. -/
theorem sum_sq_mul_eq (G : Finset ι) (f : (ι → ℤˣ) → ℝ) :
    ∑ σ, (∑ i ∈ G, sgn i σ) ^ 2 * f σ ^ 2 = G.card * ∑ σ, f σ ^ 2 +
      2 * ∑ σ, (∑ i ∈ G, sgn i σ) * f σ * ∑ i ∈ G, sgn i σ * Lap i f σ
        - 2 * ∑ i ∈ G, ∑ σ, Lap i f σ ^ 2 := by
  have h : ∑ σ, (∑ i ∈ G, sgn i σ) ^ 2 * f σ ^ 2 =
      ∑ i ∈ G, ∑ σ, sgn i σ * (∑ k ∈ G, sgn k σ) * f σ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, sq]
  rw [h, Finset.sum_congr rfl fun i hi => sum_sgn_mul G hi f, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- For every function `f` on the cube,
`E[S² f²] ≤ 2|G| E[f²] + 4(|G| - 1) ∑_{i ∈ G} E[(Lᵢ f)²]`. Stated for sums over the cube. -/
theorem sum_sq_mul_le (G : Finset ι) (f : (ι → ℤˣ) → ℝ) :
    ∑ σ, (∑ i ∈ G, sgn i σ) ^ 2 * f σ ^ 2 ≤ 2 * G.card * ∑ σ, f σ ^ 2 +
      4 * (G.card - 1) * ∑ i ∈ G, ∑ σ, Lap i f σ ^ 2 := by
  have h1 := sum_sq_mul_eq G f
  have h2 : 2 * ∑ σ, (∑ i ∈ G, sgn i σ) * f σ * ∑ i ∈ G, sgn i σ * Lap i f σ ≤
      (∑ σ, (∑ i ∈ G, sgn i σ) ^ 2 * f σ ^ 2) / 2 +
        2 * (G.card * ∑ i ∈ G, ∑ σ, Lap i f σ ^ 2) := by
    rw [Finset.sum_comm (s := G), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    have hC : (∑ i ∈ G, sgn i σ * Lap i f σ) ^ 2 ≤ G.card * ∑ i ∈ G, Lap i f σ ^ 2 := by
      refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
      simp only [mul_pow, sgn_sq, one_mul]
    nlinarith [sq_nonneg ((∑ i ∈ G, sgn i σ) * f σ - 2 * ∑ i ∈ G, sgn i σ * Lap i f σ)]
  linarith

/-! ### Orthogonality and Parseval -/

theorem sum_chi {I : Finset ι} (h : I ≠ ∅) : ∑ σ, chi I σ = 0 := by
  obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp h
  exact sum_eq_zero_of_flip i (chi_flip_of_mem hi)

theorem sum_chi_mul_chi (I K : Finset ι) :
    ∑ σ, chi I σ * chi K σ = if I = K then (Fintype.card (ι → ℤˣ) : ℝ) else 0 := by
  split_ifs with h
  · subst h
    have (σ : ι → ℤˣ) : chi I σ * chi I σ = 1 := by
      rw [chi, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => sgn_mul_self i σ
    simp [this]
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ I ↔ i ∈ K) := by
      by_contra hc
      push Not at hc
      exact h (Finset.ext hc)
    refine sum_eq_zero_of_flip i fun σ => ?_
    by_cases hI : i ∈ I
    · have hK : i ∉ K := fun hK => hi ⟨fun _ => hK, fun _ => hI⟩
      rw [chi_flip_of_mem hI, chi_flip_of_notMem hK, neg_mul]
    · have hK : i ∈ K := by by_contra hK; exact hi ⟨fun a => absurd a hI, fun a => absurd a hK⟩
      rw [chi_flip_of_notMem hI, chi_flip_of_mem hK, mul_neg]

theorem parseval (c : Finset ι → ℝ) :
    ∑ σ, (∑ I, c I * chi I σ) ^ 2 = Fintype.card (ι → ℤˣ) * ∑ I, c I ^ 2 := by
  have (σ : ι → ℤˣ) : (∑ I, c I * chi I σ) ^ 2 =
      ∑ I, ∑ K, c I * c K * (chi I σ * chi K σ) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => by ring
  simp only [this]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_chi_mul_chi, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

theorem Lap_expansion (i : ι) (c : Finset ι → ℝ) (σ : ι → ℤˣ) :
    Lap i (fun σ => ∑ I, c I * chi I σ) σ = ∑ I, (if i ∈ I then c I else 0) * chi I σ := by
  have (I : Finset ι) : (if i ∈ I then c I else 0) * chi I σ = c I * Lap i (chi I) σ := by
    rw [Lap_chi]; split_ifs <;> ring
  simp only [this]
  simp only [Lap]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun I _ => by ring

/-- `∑ᵢ wᵢ E[(Lᵢ f)²] ≤ r E[f²]` when `f` has weighted degree at most `r`. -/
theorem sum_weight_Lap_le (w : ι → ℝ) {r : ℝ} (c : Finset ι → ℝ)
    (hc : ∀ I, c I ≠ 0 → ∑ i ∈ I, w i ≤ r) :
    ∑ i, w i * ∑ σ, Lap i (fun σ => ∑ I, c I * chi I σ) σ ^ 2 ≤
      r * ∑ σ, (∑ I, c I * chi I σ) ^ 2 := by
  simp only [Lap_expansion, parseval]
  have h (i : ι) : w i * ((Fintype.card (ι → ℤˣ) : ℝ) * ∑ I, (if i ∈ I then c I else 0) ^ 2) =
      Fintype.card (ι → ℤˣ) * ∑ I, (if i ∈ I then w i else 0) * c I ^ 2 := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, mul_left_comm r, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter]
  by_cases h0 : c I = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_right (hc I h0) (sq_nonneg _)

end Paper1Signs
