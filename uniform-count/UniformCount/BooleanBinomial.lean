module

public import UniformCount.BooleanDegree
public import Mathlib.RingTheory.Binomial
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring

/-! Binomial coefficients have their expected Boolean degree even for negative
integer labels. Cyclic zero indicators have degree one less than the modulus
when the modulus is a power of the characteristic. -/

public section
namespace UniformCount
open Finset

variable {R : Type} [CommRing R]

/-- Pascal's rule gives the degree bound first for a unit step, then for every
integer step by telescoping, with no restriction on the characteristic. -/
theorem DiffDegree.int_choose (j : ℕ) :
    DiffDegree j (fun x : ℤ => ((Ring.choose x j : ℤ) : R)) := by
  induction j with
  | zero =>
    simp only [Ring.choose_zero_right, Int.cast_one]
    exact const _ _
  | succ j ih =>
    let f := fun x : ℤ => ((Ring.choose x (j + 1) : ℤ) : R)
    have hstep : DiffDegree j (fun x : ℤ => f (x + 1) - f x) := by
      simpa only [f, Ring.choose_succ_succ, Int.cast_add, add_sub_cancel_right] using ih
    intro y
    change DiffDegree j (fun x => f (x + y) - f x)
    induction y using Int.induction_on with
    | zero => simp only [add_zero, sub_self]; exact const _ _
    | succ n hn =>
      convert (hstep.shift n).add hn using 1
      funext x
      rw [← add_assoc]
      ring
    | pred n hn =>
      convert hn.sub (hstep.shift (- (n : ℤ) - 1)) using 1
      funext x
      rw [add_assoc x (_ - 1) 1, sub_add_cancel]
      ring

theorem DiffDegree.nat_choose (j : ℕ) :
    DiffDegree j (fun x : ℕ => (x.choose j : R)) := by
  have h := (DiffDegree.int_choose (R := R) j).comp (Nat.castAddMonoidHom ℤ)
  change DiffDegree j (fun x : ℕ => ((Ring.choose (x : ℤ) j : ℤ) : R)) at h
  simpa only [Ring.choose_natCast, Int.cast_natCast] using h

variable {p : ℕ} [Fact p.Prime]

/-- The first e binomial coefficients are periodic modulo p with period e = p^k. -/
theorem choose_period {k j : ℕ} (hj : j < p ^ k) (x : ℕ) :
    ((x + p ^ k).choose j : ZMod p) = x.choose j := by
  rw [Nat.add_choose_eq, Nat.cast_sum, sum_eq_single (j, 0)]
  · simp
  · intro u hu hne
    have hh := Finset.mem_antidiagonal.mp hu
    have hn : u.2 ≠ 0 := by
      intro he
      apply hne
      exact Prod.ext (by dsimp; omega) he
    have hz : ((p ^ k).choose u.2 : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr ((Fact.out : p.Prime).dvd_choose_pow hn (by omega))
    rw [Nat.cast_mul, hz, mul_zero]
  · simp

theorem choose_mod {k j : ℕ} (hj : j < p ^ k) (x : ℕ) :
    ((x % p ^ k).choose j : ZMod p) = x.choose j := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : x < p ^ k
    · rw [Nat.mod_eq_of_lt h]
    rw [Nat.mod_eq_sub_mod (le_of_not_gt h), ih (x - p ^ k) (by omega),
        ← choose_period hj (x - p ^ k), Nat.sub_add_cancel (le_of_not_gt h)]

/-- A one-variable formula for the zero indicator. -/
theorem choose_indicator {e : ℕ} (k : ℕ) (he : e = p ^ k) (x : ℕ) :
    ((x + (e - 1)).choose (e - 1) : ZMod p) =
      if (x : ZMod e) = 0 then 1 else 0 := by
  subst e
  have hpos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos _
  have hj : p ^ k - 1 < p ^ k := by omega
  rw [← choose_mod hj, Nat.add_mod, Nat.mod_eq_of_lt hj]
  simp only [ZMod.natCast_eq_zero_iff]
  split
  next h =>
    rw [Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_eq_of_lt hj, Nat.choose_self, Nat.cast_one]
  next h =>
    have hl := Nat.mod_lt x hpos
    have hh : x % p ^ k ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.choose_eq_zero_of_lt
      (by omega), Nat.cast_zero]

theorem DiffDegree.cyclic_zero {e : ℕ} (k : ℕ) (he : e = p ^ k) :
    DiffDegree (e - 1) (fun x : ℕ => if (x : ZMod e) = 0 then (1 : ZMod p) else 0) := by
  simpa only [choose_indicator k he] using
    (DiffDegree.nat_choose (R := ZMod p) (e - 1)).shift (e - 1)

theorem DiffDegree.zmod_zero {e : ℕ} (k : ℕ) (he : e = p ^ k) :
    DiffDegree (e - 1) (fun x : ZMod e => if x = 0 then (1 : ZMod p) else 0) := by
  let : NeZero e := ⟨by rw [he]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  apply DiffDegree.descend (Nat.castAddMonoidHom (ZMod e))
    (fun x => ⟨x.val, ZMod.natCast_zmod_val x⟩)
  exact DiffDegree.cyclic_zero k he

end UniformCount
