module

public import CoprimeThirds.Definitions

/-! # Counting full residue classes of a cyclic quotient -/

@[expose] public section
open Finset

namespace CoprimeThirds

variable {n p : ℕ} [NeZero n] [NeZero p]

theorem card_cast_fiber (hp : p ∣ n) (r : ZMod p) :
    (univ.filter fun x : ZMod n => ZMod.castHom hp (ZMod p) x = r).card = n / p := by
  have hr := r.val_lt
  have hlt (i : ℕ) (hi : i ∈ range (n / p)) : r.val + p * i < n := by
    have hm := Nat.mul_le_mul_left p (mem_range.mp hi)
    rw [Nat.mul_div_cancel' hp] at hm
    change p * (i + 1) ≤ n at hm
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  rw [← card_range (n / p)]
  symm
  refine card_bij' (fun i _ => ↑(r.val + p * i)) (fun x _ => x.val / p) ?_ ?_ ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, add_zero, ZMod.natCast_zmod_val]
  · intro x _
    exact mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd hp x.val_lt)
  · intro i hi
    rw [ZMod.val_natCast_of_lt (hlt i hi), Nat.add_mul_div_left _ _ (NeZero.pos p),
      Nat.div_eq_of_lt hr, zero_add]
  · intro x hx
    have he : x.val % p = r.val := by
      have hh := (mem_filter.mp hx).2
      rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hh
      rw [← ZMod.val_natCast, hh]
    rw [← he, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem card_cast_filter (hp : p ∣ n) (A : Finset (ZMod p)) :
    (univ.filter fun x : ZMod n => ZMod.castHom hp (ZMod p) x ∈ A).card = A.card * (n / p) := by
  rw [← sum_card_fiberwise_eq_card_filter]
  simp_rw [card_cast_fiber]
  simp

end CoprimeThirds
