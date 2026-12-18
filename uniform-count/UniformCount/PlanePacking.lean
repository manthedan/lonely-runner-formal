module

public import UniformCount.Packing
public import UniformCount.Power
public import UniformCount.Composite
import Mathlib.Tactic.Ring

/-! The exact multiwise bound in rank two (Groups §1, equation (1)).
Only the elementary plane at a prime needs a short zero theorem. -/

public section
namespace UniformCount
open Finset
variable {I : Type} {p b c l : ℕ}

private theorem plane_aux (hp : p.Prime) (j d : ℕ) (hd : d = p^j)
    (a : I → ZMod p × ZMod p) (S : Finset I) (hs : 2*(p-1) + (d-1) < S.card) :
    ∃ t ⊆ S, t.Nonempty ∧ ∑ i ∈ t, a i = 0 ∧ d ∣ t.card := by
  let e := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let v (i : Fin S.card) := ((a (e i)).1, (a (e i)).2, (1 : ZMod d))
  obtain ⟨t, ht, hz⟩ := power_zero hp 1 j (pow_one p).symm hd v hs
  refine ⟨t.map e, ?_, ht.map, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (S.equivFin.symm i).property
  simp only [v, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero,
    sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hz
  rw [sum_map, card_map, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  exact ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩

private theorem plane_zero (hp : p.Prime) (a : I → ZMod p × ZMod p) (S : Finset I)
    (hs : 2*p ≤ S.card+1) : ∃ t ⊆ S, t.Nonempty ∧ ∑ i ∈ t, a i = 0 := by
  have := hp.pos
  obtain ⟨t, h, ht, hz, _⟩ := plane_aux hp 0 1 rfl a S (by omega)
  exact ⟨t, h, ht, hz⟩

theorem plane_short (hp : p.Prime) (a : I → ZMod p × ZMod p) (S : Finset I)
    (hs : 3*p ≤ S.card+2) : ∃ t ⊆ S, t.Nonempty ∧ ∑ i ∈ t, a i = 0 ∧ t.card ≤ p := by
  classical
  have := hp.two_le
  obtain ⟨U, hU, hsize⟩ := exists_subset_card_eq (show 3*p-2 ≤ S.card by omega)
  obtain ⟨t, ht, hn, hz, hd⟩ := plane_aux hp 1 p (pow_one p).symm a U (by omega)
  by_cases h : t.card ≤ p
  · exact ⟨t, ht.trans hU, hn, hz, h⟩
  have h2 : t.card = 2*p := by
    obtain ⟨k, hk⟩ := hd
    have hle := card_le_card ht
    rcases lt_trichotomy k 2 with hk' | rfl | hk'
    · have := Nat.mul_le_mul_left p (show k ≤ 1 by omega)
      omega
    · omega
    · have := Nat.mul_le_mul_left p (show 3 ≤ k by omega)
      omega
  obtain ⟨u, hu, huc⟩ := exists_subset_card_eq (show 2*p-1 ≤ t.card by omega)
  obtain ⟨w, hw, hwne, hwz⟩ := plane_zero hp a u (by omega)
  have hwt := hw.trans hu
  by_cases hsmall : w.card ≤ p
  · exact ⟨w, hwt.trans (ht.trans hU), hwne, hwz, hsmall⟩
  have := card_le_card hw
  have := card_sdiff_add_card_eq_card hwt
  refine ⟨t \ w, sdiff_subset.trans (ht.trans hU), card_pos.mp (by omega), ?_, by omega⟩
  simpa only [hwz, add_zero, hz] using sum_sdiff (f := a) hwt

theorem plane_prime_packs (hp : p.Prime) (a : I → ZMod p × ZMod p) (S : Finset I)
    (hl : 1 ≤ l) (hs : p + l*p ≤ S.card+1) : Packs a S l := by
  classical
  induction l, hl using Nat.le_induction generalizing S with
  | base => exact Packs.single (plane_zero hp a S (by omega))
  | succ l hl ih =>
    rw [Nat.succ_mul] at hs
    have := Nat.mul_le_mul_right p hl
    obtain ⟨t, ht, hn, hz, hc⟩ := plane_short hp a S (by omega)
    exact Packs.cons ht hn hz (ih _ (by have := card_sdiff_add_card_eq_card ht; omega))

private theorem cyclic_packs (hc : 0 < c) (a : I → ZMod 1 × ZMod c) (S : Finset I)
    (hl : 1 ≤ l) (hs : l*c ≤ S.card) : Packs a S l := by
  classical
  let : NeZero c := ⟨hc.ne'⟩
  have step (U : Finset I) (h : c ≤ U.card) :
      ∃ t ⊆ U, t.Nonempty ∧ ∑ i ∈ t, a i = 0 ∧ t.card ≤ c := by
    obtain ⟨u, hu, he⟩ := exists_subset_card_eq h
    obtain ⟨t, ht, hn, hz⟩ := force_of_card a u (by simp [Fintype.card_prod, ZMod.card, he])
    exact ⟨t, ht.trans hu, hn, hz, (card_le_card ht).trans he.le⟩
  induction l, hl using Nat.le_induction generalizing S with
  | base =>
    obtain ⟨t, ht, hn, hz, _⟩ := step S (by omega)
    exact Packs.single ⟨t, ht, hn, hz⟩
  | succ l _ ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨t, ht, hn, hz, hc⟩ := step S (by omega)
    exact Packs.cons ht hn hz (ih _ (by have := card_sdiff_add_card_eq_card ht; omega))

theorem plane_packs (hb : 0 < b) (hc : 0 < c) (hbc : b ∣ c) (hl : 1 ≤ l)
    (a : I → ZMod b × ZMod c) (S : Finset I) (hs : b + l*c ≤ S.card+1) : Packs a S l := by
  induction b using Nat.strong_induction_on generalizing I c with
  | ind b ih =>
    by_cases h : b = 1
    · subst b
      exact cyclic_packs hc a S hl (by omega)
    obtain ⟨p, hp, d, rfl⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨u, rfl⟩ := hbc
    revert a
    rw [Nat.mul_assoc] at hs hc ⊢
    intro a
    have hd := Nat.pos_of_mul_pos_left hb
    have he := Nat.pos_of_mul_pos_left hc
    let : NeZero (p*d) := ⟨hb.ne'⟩
    let : NeZero (p*(d*u)) := ⟨hc.ne'⟩
    let j := d + l*(d*u) - 1
    have hx : 0 < l*(d*u) := Nat.mul_pos hl he
    have hj : j+1 = d+l*(d*u) := by unfold j; omega
    have hbudget : p + j*p ≤ S.card+1 := by
      rw [add_comm p, ← Nat.succ_mul, Nat.succ_eq_add_one, hj]
      convert hs using 1
      ring
    let v (i : I) : ZMod p × ZMod p := ((a i).1.val, (a i).2.val)
    obtain ⟨B, hdis, hB⟩ := plane_prime_packs hp v S (by omega : 1 ≤ j) hbudget
    let w (i : Fin j) : ZMod d × ZMod (d*u) :=
      (↑((∑ x ∈ B i, (a x).1.val) / p), ↑((∑ x ∈ B i, (a x).2.val) / p))
    let f : ZMod d × ZMod (d*u) →+ ZMod (p*d) × ZMod (p*(d*u)) :=
      { toFun := fun t => ((inclusion p d t.1).2.2, (inclusion p (d*u) t.2).2.2)
        map_zero' := by simp
        map_add' := by intros; simp }
    have hpack := ih d (lt_mul_of_one_lt_left hd hp.one_lt) hd he (dvd_mul_right d u)
      w univ (by rw [card_univ, Fintype.card_fin, hj])
    refine hpack.expand B (fun _ _ _ _ hij => hdis hij)
      (fun i _ => ⟨(hB i).1, (hB i).2.1⟩) f ?_
    intro i _
    have hz := (hB i).2.2
    simp only [v, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero] at hz
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    exact ⟨lift_block _ _ hz.1, lift_block _ _ hz.2⟩

end UniformCount
