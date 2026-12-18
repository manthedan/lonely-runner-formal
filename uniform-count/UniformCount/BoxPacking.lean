module

public import UniformCount.PlanePacking
import Mathlib.Tactic.Ring

/-! The second inequality of Groups (1) with the same explicit constant as
the short vector zero theorem. We keep the savings of two packets. -/

public section
namespace UniformCount
open Finset

theorem box_packs {I : Type} {a b c l : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ∣ b) (hbc : b ∣ c) (hl : 1 ≤ l)
    (v : I → ZMod a × ZMod b × ZMod c) (S : Finset I)
    (hs : 2 * 10^114 * (a-1) + 1 + b + l*c ≤ S.card + 2*a) :
    Packs v S l := by
  classical
  obtain ⟨d, rfl⟩ := hab
  obtain ⟨e, rfl⟩ := dvd_trans (dvd_mul_right a d) hbc
  have hd := Nat.pos_of_mul_pos_left hb
  have he := Nat.pos_of_mul_pos_left hc
  have hde := Nat.dvd_of_mul_dvd_mul_left ha hbc
  let : NeZero (a*d) := ⟨hb.ne'⟩
  let : NeZero (a*e) := ⟨hc.ne'⟩
  let j := d + l*e - 2
  have hj : j+2 = d+l*e := by
    have := Nat.mul_pos hl he
    unfold j
    omega
  let r (i : I) : ZMod a × ZMod a × ZMod a :=
    ((v i).1, (v i).2.1.val, (v i).2.2.val)
  have hbudget : 2 * adBound 3 * (a-1) + 1 + a*j ≤ S.card := by
    have hx : a*j + 2*a = a*d + l*(a*e) := by
      calc
        _ = a*(j+2) := by ring
        _ = _ := by rw [hj]; ring
    rw [show adBound 3 = 10^114 by decide]
    omega
  obtain ⟨B, hbsize, hdis, hB⟩ :=
    extract_blocks ha r (composite_zero_strong ha r) S j hbudget
  let w (t : Finset I) : ZMod d × ZMod e :=
    (↑((∑ x ∈ t, (v x).2.1.val) / a), ↑((∑ x ∈ t, (v x).2.2.val) / a))
  let f : ZMod d × ZMod e →+ ZMod a × ZMod (a*d) × ZMod (a*e) :=
    { toFun := fun t => (0, (inclusion a d t.1).2.2, (inclusion a e t.2).2.2)
      map_zero' := by simp
      map_add' := by intros; simp }
  have pack := plane_packs hd he hde hl w B (by omega)
  refine pack.expand id hdis
    (fun t ht => ⟨(hB t ht).1, card_pos.mp ((hB t ht).2.1.symm ▸ ha)⟩) f ?_
  intro t ht
  have hz := (hB t ht).2.2
  simp only [r, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero] at hz
  simp only [id, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  exact ⟨hz.1, lift_block _ _ hz.2.1, lift_block _ _ hz.2.2⟩

end UniformCount
