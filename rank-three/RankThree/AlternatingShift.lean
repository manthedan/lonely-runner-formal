module

public import RankThree.BooleanCancellation
import Mathlib.Tactic.Ring

/-! Alternating on the inside positions lowers the degree in the remaining
variables by the number of positions. -/

public section
namespace RankThree
open Finset

variable {A R ι : Type} [AddCommMonoid A] [CommRing R] {n : ℕ} {f : A → R}

theorem DiffDegree.alternating_shift (hf : DiffDegree n f) (a : ι → A)
    (S : Finset ι) (hs : S.card ≤ n) :
    DiffDegree (n - S.card) (fun x => ∑ U ∈ S.powerset,
      (-1 : R)^U.card * f ((∑ i ∈ U, a i) + x)) := by
  classical
  induction S using Finset.induction_on generalizing n f with
  | empty => simpa using hf
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hs ⊢
    cases n with
    | zero => omega
    | succ n =>
      let g := fun x => f x - f (x + a i)
      have hg : DiffDegree n g := by simpa only [neg_sub, g] using (hf (a i)).neg
      rw [Nat.succ_sub_succ_eq_sub]
      convert ih hg (by omega) using 1
      funext x
      rw [sum_powerset_insert hi, ← sum_add_distrib]
      apply sum_congr rfl
      intro t ht
      have hit : i ∉ t := fun h => hi (mem_powerset.mp ht h)
      rw [card_insert_of_notMem hit, sum_insert hit, pow_succ, add_assoc (a i), add_comm (a i)]
      unfold g
      ring

/-- Transfer an outside cancellation law across a family of inside positions. -/
theorem transfer_alternating {B : Type} (a : ι → A) (S : Finset ι)
    (T : Finset B) (w : B → R) (b : B → A) (hf : DiffDegree n f)
    {r : ℕ} (hr : n < r + S.card)
    (hc : ∀ d (g : A → R), DiffDegree d g → d < r → ∑ j ∈ T, w j * g (b j) = 0) :
    ∑ j ∈ T, w j * ∑ U ∈ S.powerset, (-1 : R)^U.card * f ((∑ i ∈ U, a i) + b j) = 0 := by
  by_cases h : S.card ≤ n
  · exact hc _ _ (hf.alternating_shift a S h) (by omega)
  · apply sum_eq_zero
    intro j _
    rw [(hf.shift (b j)).alternating a S (by omega), mul_zero]

/-- Evaluation at zero of the top binomial with a unit negative shift. -/
theorem choose_neg_one (m : ℕ) : (Ring.choose (-1 : ℤ) m : ℤ) = (-1 : ℤ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Ring.choose_succ_succ (-1 : ℤ) m
    rw [neg_add_cancel, Ring.choose_zero_succ, ih] at h
    rw [pow_succ, mul_neg_one]
    omega

theorem choose_shift_zero (m : ℕ) (x : ℤ) (hx : 1 ≤ x) (hx' : x ≤ m) :
    (Ring.choose (x + -1) m : ℤ) = 0 := by
  rw [show x + -1 = ((x-1).toNat : ℤ) by omega, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

end RankThree
