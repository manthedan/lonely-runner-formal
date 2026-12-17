module

public import EvenCubes.Matching

/-!
# Arithmetic of lifts in a cyclic group

The kernel of reduction modulo `g` in order `m = g*q` consists of the
images of the injective homomorphism `t ↦ g*t` from the group of order `q`.
-/

@[expose] public section

namespace EvenCubes

namespace Cyclic

variable {g q m : ℕ} [NeZero g] [NeZero q] [NeZero m]

def expand (g m : ℕ) (x : ZMod q) : ZMod m := ↑(g * x.val)

omit [NeZero g] [NeZero q] [NeZero m] in
theorem expand_nat (hm : m = g * q) (x : ℕ) :
    expand g m (x : ZMod q) = ↑(g * x) := by
  simp only [expand, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  rw [hm]
  exact Nat.ModEq.mul_left' _ (Nat.mod_mod _ _)

omit [NeZero g] [NeZero q] [NeZero m] in
def steps (hm : m = g * q) : ZMod q →+ ZMod m where
  toFun := expand g m
  map_zero' := by simp [expand]
  map_add' x y := by
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_add,
      expand_nat hm, expand_nat hm, expand_nat hm, mul_add, Nat.cast_add]

omit [NeZero g] [NeZero m] in
theorem steps_nat (hm : m = g * q) (x : ℕ) :
    steps hm (x : ZMod q) = ↑(g * x) :=
  expand_nat hm x

omit [NeZero m] in
theorem steps_injective (hm : m = g * q) : Function.Injective (steps hm) := by
  intro x y h
  change (↑(g * x.val) : ZMod m) = ↑(g * y.val) at h
  rw [ZMod.natCast_eq_natCast_iff, hm] at h
  have he := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.mul_left_cancel' (NeZero.ne g) h)
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at he

omit [NeZero m] in
omit [NeZero g] in
theorem steps_cast (hm : m = g * q) (x : ZMod q) : ((steps hm x).cast : ZMod g) = 0 := by
  change ((↑(g * x.val) : ZMod m).cast : ZMod g) = 0
  rw [ZMod.cast_natCast (show g ∣ m from ⟨q, hm⟩), ZMod.natCast_eq_zero_iff]
  exact dvd_mul_right _ _

omit [NeZero g] in
theorem exists_steps (hm : m = g * q) (s : ZMod m) (hs : (s.cast : ZMod g) = 0) :
    ∃ x, steps hm x = s := by
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hs
  exact ⟨↑(s.val / g), by rw [steps_nat, Nat.mul_div_cancel' hs, ZMod.natCast_zmod_val]⟩

end Cyclic

open Cyclic

/-- On a fiber of reduction modulo `g`, translation by `n` is a single
cycle when `gcd(n,gq) = g`. Includes the one-point fiber. -/
theorem cyclic_lifts {n g q : ℕ} [NeZero g] [NeZero q] (hgn : g ∣ n)
    (hn : Nat.gcd n (g*q) = g) (i : ZMod g) :
    ∃ l : ZMod q → ZMod (g*q), Function.Injective l ∧ (∀ r, (l r).cast = i) ∧
      (∀ s : ZMod (g*q), s.cast = i → ∃ r, l r = s) ∧ (∀ r, l (r+1) = l r + n) := by
  let u : ZMod q := ↑(n / g)
  have hu : IsUnit u := lift_step_unit (NeZero.pos g) hgn hn
  have hd := dvd_mul_right g q
  let t : ZMod q →+ ZMod (g*q) := steps rfl
  refine ⟨fun r => ↑i.val + t (u * r), ?_, ?_, ?_, ?_⟩
  · intro a b h
    exact hu.mul_right_inj.mp (steps_injective rfl (add_left_cancel h))
  · intro r
    rw [ZMod.cast_add hd, ZMod.cast_natCast hd, ZMod.natCast_zmod_val,
      show (t (u*r)).cast = (0 : ZMod g) from steps_cast rfl _, add_zero]
  · intro s hs
    have h : ((s - ↑i.val).cast : ZMod g) = 0 := by
      rw [ZMod.cast_sub hd, ZMod.cast_natCast hd, ZMod.natCast_zmod_val, hs, sub_self]
    obtain ⟨x,hx⟩ := exists_steps (q := q) rfl _ h
    obtain ⟨r,hr⟩ := hu.unit.mulLeft.surjective x
    change u * r = x at hr
    refine ⟨r, ?_⟩
    change (↑i.val : ZMod (g*q)) + t (u * r) = s
    change t x = _ at hx
    rw [hr, hx, add_sub_cancel]
  · intro r
    have he : t u = n := by
      change steps rfl (↑(n/g) : ZMod q) = (n : ZMod (g*q))
      rw [steps_nat, Nat.mul_div_cancel' hgn]
    dsimp only
    rw [mul_add, mul_one, map_add, he, add_assoc]

end EvenCubes
