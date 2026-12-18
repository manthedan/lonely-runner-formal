module

public import UniformCount.Shift
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Full-rank rounding on a fixed support (Limits §6). The columns w are
integral relations already multiplied by the kernel-order factor D. The
bound depends on those columns, never on the chosen representative z. -/

public section
namespace UniformCount
open Finset
variable {I J G V : Type} [Fintype J] [AddCommGroup G] [AddCommGroup V]
  {m n b : ℕ}

/-- Round the real coefficients in multiples of b. -/
theorem round_relations (hb : 0 < b) (z : I → ℤ) (w : J → I → ℤ)
    (α : J → ℝ) (t : I → ℝ) (he : ∀ i, t i = (z i : ℝ) + ∑ j, α j * (w j i : ℝ)) :
    ∃ c : J → ℤ, ∀ i, |((z + b • ∑ j, c j • w j) i : ℝ) - t i| ≤
      b * ∑ j, |(w j i : ℝ)| := by
  let c (j) := ⌊α j / b⌋
  have hc (j) : |b*(c j : ℝ) - α j| ≤ b := by
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have h₁ := (le_div_iff₀ hb').mp (Int.floor_le (α j / b))
    have h₂ := (div_lt_iff₀ hb').mp (Int.lt_floor_add_one (α j / b))
    unfold c
    rw [abs_le]
    constructor <;> linarith
  refine ⟨c,fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  simp only [nsmul_eq_mul, zsmul_eq_mul, Int.cast_add,
    Int.cast_mul, Int.cast_natCast, Int.cast_sum, he, add_sub_add_left_eq_sub, mul_sum,
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _)

/-- An entire run of m+1 permitted values forces the step into
factorial torsion. This works even when the group order is unbounded. -/
theorem progression_torsion (hm : 1 ≤ m) (A : Finset G) (hA : A.card < m)
    (x y : G) (hr : ∀ j : ℕ, j ≤ m → x + j • y ∈ A) : (m-1).factorial • y = 0 := by
  by_contra hne
  apply hA.not_ge
  apply shift_growth hm (fun _ => y) (fun _ => hne) x A
  intro s
  rw [sum_const]
  exact hr _ (by simpa using s.card_le_univ)

private theorem shifted_slack {u v : ℤ} {t S C : ℝ} (j : ℕ) (hj : j ≤ m)
    (hv : |(v:ℝ)| ≤ S) (hu : |(u:ℝ) - t| ≤ b*S)
    (hl : (b+(m:ℝ))*S < t) (hh : t+(b+(m:ℝ))*S ≤ C) :
    0 < u + j • v ∧ ((u + j • v : ℤ) : ℝ) ≤ C := by
  have h : |(j:ℝ)*(v:ℝ)| ≤ m*S := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (Nat.cast_le.mpr hj) hv (abs_nonneg _) (Nat.cast_nonneg _)
  rw [abs_le] at hu h
  have hpos : 0 < (u:ℝ) + j*(v:ℝ) := by linarith
  rw [nsmul_eq_mul]
  exact ⟨by exact_mod_cast hpos, by push_cast; linarith⟩

/-- If the supported point has sufficient two-sided slack, the formal mark
itself is attained. The map φ sums the class representatives with integral
coefficients. Only feasibility on strictly positive counts is needed. -/
theorem full_rank_round (hm : 1 ≤ m) (φ : (I → ℤ) →+ G) (π : G →+ V)
    (A : Finset G) (hA : A.card < m) (C : I → ℝ) (z : I → ℤ)
    (hz : π (φ (n • z)) = 0) (w : J → I → ℤ) (hw : ∀ j, π (φ (w j)) = 0)
    (t : I → ℝ) (α : J → ℝ)
    (he : ∀ i, t i = ((n • z) i : ℝ) + ∑ j, α j * (w j i : ℝ))
    (slack : ∀ i, let R := ((m-1).factorial + (m:ℝ)) * ∑ j, |(w j i : ℝ)|
                  R < t i ∧ t i + R ≤ C i)
    (ha : ∀ u : I → ℤ, (∀ i, 0 < u i ∧ (u i : ℝ) ≤ C i) → π (φ u) = 0 → φ u ∈ A) :
    φ (n • z) ∈ A := by
  let b := (m-1).factorial
  obtain ⟨c,hc⟩ := round_relations (Nat.factorial_pos (m-1)) (n • z) w α t he
  let u := n • z + b • ∑ j, c j • w j
  have hu : π (φ u) = 0 := by
    unfold u
    rw [map_add, map_add, hz]
    simp only [map_nsmul, map_sum, map_zsmul, hw, smul_zero, sum_const_zero,
      zero_add]
  have hbase : φ u ∈ A := by
    apply ha _ _ hu
    intro i
    simpa using shifted_slack (b := b) (u := u i) (v := 0) 0 (Nat.zero_le m)
      (by simp; exact sum_nonneg fun _ _ => abs_nonneg _) (hc i) (slack i).1 (slack i).2
  have hk (j : J) : b • φ (w j) = 0 := by
    apply progression_torsion hm A hA (φ u)
    intro l hl
    rw [← map_nsmul, ← map_add]
    apply ha
    · intro i
      exact shifted_slack (b := b) (u := u i) (v := w j i) l hl
        (single_le_sum (f := fun j => |(w j i : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ j))
        (hc i) (slack i).1 (slack i).2
    · rw [map_add, map_nsmul, map_add, map_nsmul, hu, hw, smul_zero, add_zero]
  have heq : φ u = φ (n • z) := by
    unfold u
    rw [map_add, map_nsmul φ b, map_sum, smul_sum]
    have hzero (j) : b • φ (c j • w j) = 0 := by
      rw [map_zsmul, smul_comm, hk, smul_zero]
    simp only [hzero, sum_const_zero, add_zero]
  rwa [← heq]

end UniformCount
