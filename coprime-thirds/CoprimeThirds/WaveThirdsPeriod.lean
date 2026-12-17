module

public import CoprimeThirds.Kneser
public import CoprimeThirds.MultiplesAux

/-! Identifying a period of prescribed index in the cyclic group. -/

@[expose] public section
namespace CoprimeThirds.ThirdsSplit
open Finset Kneser
open scoped Pointwise

variable {n : ℕ} [NeZero n] {D : Finset (ZMod n)}

lemma period_cast {m : ℕ} [NeZero m] (hd : m ∣ n) (hc : m * #(period D) = n) :
    period D = univ.filter fun x => ZMod.castHom hd (ZMod m) x = 0 := by
  refine eq_of_subset_of_card_le ?_ (by
    rw [card_cast_fiber]
    exact ((congrArg (· / m) hc.symm).trans (Nat.mul_div_cancel_left _ (NeZero.pos m))).le)
  intro y hy
  let H : AddSubgroup (ZMod n) := {
    carrier := ↑(period D)
    zero_mem' := zero_period D
    add_mem' := fun hx hy => period_add hx hy
    neg_mem' := fun hx => period_neg hx }
  let : Fintype H := Fintype.ofFinset (period D) (fun _ => Iff.rfl)
  have h : #(period D) • y = 0 := by
    have he : Fintype.card H = #(period D) := Fintype.card_ofFinset ..
    rw [← he]
    exact congrArg (fun z : H => (z : ZMod n)) (card_nsmul_eq_zero (x := (⟨y,hy⟩ : H)))
  have hh : n ∣ #(period D) * y.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul]
    exact h
  have hpos : 0 < #(period D) := card_pos.mpr ⟨0,zero_period _⟩
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
  apply Nat.dvd_of_mul_dvd_mul_left hpos
  rwa [mul_comm _ m,hc]

end CoprimeThirds.ThirdsSplit
