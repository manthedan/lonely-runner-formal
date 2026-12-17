module

public import Mathlib

/-! # Periodic populations and independent CRT tests (§2)

Translation between two fibres of a new reduction map preserves the
previous tests when the moduli are coprime. -/

@[expose] public section

namespace EvenCubes.Marking

open Finset

variable {M d q : ℕ} {F : Finset (ZMod M)}

/-- Membership is invariant under all translations by multiples of `d`. -/
def Periodic (F : Finset (ZMod M)) (d : ℕ) : Prop :=
  ∀ x y : ZMod M, x ∈ F ↔ x + d * y ∈ F

theorem Periodic.inter {G : Finset (ZMod M)} (hF : Periodic F d) (hG : Periodic G q) :
    Periodic (F ∩ G) (d * q) := by
  intro x y
  rw [mem_inter, mem_inter, Nat.cast_mul]
  exact and_congr (by simpa only [mul_assoc] using hF x (q * y))
    (by simpa only [mul_assoc, mul_left_comm] using hG x (d * y))

/-- Lift a set of residues to a larger modulus. -/
def lift [NeZero M] (E : Finset (ZMod q)) : Finset (ZMod M) :=
  univ.filter fun x ↦ (x.cast : ZMod q) ∈ E

@[simp] theorem mem_lift [NeZero M] {E : Finset (ZMod q)} {x : ZMod M} :
    x ∈ lift E ↔ (x.cast : ZMod q) ∈ E := by simp [lift]

theorem periodic_lift [NeZero M] (hq : q ∣ M) (E : Finset (ZMod q)) :
    Periodic (lift E : Finset (ZMod M)) q := by
  intro x y
  rw [mem_lift, mem_lift, ZMod.cast_add hq, ZMod.cast_mul hq, ZMod.cast_natCast hq,
    ZMod.natCast_self, zero_mul, add_zero]

private theorem fibre_eq (hF : Periodic F d) (hq : q ∣ M) (hc : d.Coprime q)
    (a b : ZMod q) :
    (F.filter fun x ↦ x.cast = a).card = (F.filter fun x ↦ x.cast = b).card := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime d q).mpr hc
  obtain ⟨y, hy⟩ := ZMod.castHom_surjective hq (↑u⁻¹ * (b - a))
  have ht : ((d * y : ZMod M).cast : ZMod q) = b - a := by
    rw [ZMod.cast_mul hq, ZMod.cast_natCast hq, ← hu]
    rw [ZMod.castHom_apply] at hy
    rw [hy, Units.mul_inv_cancel_left]
  refine card_bijective (fun x ↦ x + d * y) (Equiv.addRight (d * y)).bijective ?_
  intro x
  rw [mem_filter, mem_filter, ZMod.cast_add hq, ht, ← hF x y]
  rw [← add_sub_assoc, sub_eq_iff_eq_add, add_comm b a, add_left_inj]

/-- CRT independence inside any population determined by previous coprime
residues. The identity is exact even if the population is empty. -/
theorem periodic_count [NeZero M] [NeZero q] (hF : Periodic F d) (hq : q ∣ M)
    (hc : d.Coprime q) (E : Finset (ZMod q)) :
    q * (F ∩ lift E).card = E.card * F.card := by
  let k := (F.filter fun x ↦ x.cast = (0 : ZMod q)).card
  have h (T : Finset (ZMod q)) : (F ∩ lift T).card = T.card * k := by
    have hi : F ∩ lift T = F.filter fun x ↦ (x.cast : ZMod q) ∈ T := by
      ext x
      rw [mem_inter, mem_lift, mem_filter]
    rw [hi, ← sum_card_fiberwise_eq_card_filter, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun a _ ↦ fibre_eq hF hq hc a 0
  have hall : (lift (univ : Finset (ZMod q)) : Finset (ZMod M)) = univ := by
    ext x
    simp
  have he := h univ
  rw [hall, inter_univ, card_univ, ZMod.card] at he
  rw [h E, he, mul_left_comm]

variable [NeZero M]

/-- The initial population of classes that pass the first test in §2. -/
def initial (M : ℕ) [NeZero M] : Finset (ZMod M) :=
  univ.filter fun x ↦ (M.gcd 15).Coprime x.val

private def coprimeClasses (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter fun x ↦ x.val.Coprime q

private theorem initial_eq [NeZero (M.gcd 15)] :
    initial M = lift (coprimeClasses (M.gcd 15)) := by
  ext x
  simp only [initial, mem_filter, mem_univ, true_and, mem_lift, coprimeClasses]
  rw [Nat.coprime_comm, ← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime,
    ZMod.natCast_val, ZMod.natCast_zmod_val]

private theorem coprimeClasses_bound [NeZero q] (hq : q ∣ 15) :
    8 * q ≤ 15 * (coprimeClasses q).card := by
  have hpos := NeZero.pos q
  have hle := Nat.le_of_dvd (by decide) hq
  interval_cases q <;> first | exact absurd hq (by decide) | exact of_decide_eq_true rfl

theorem initial_bound : 8 * M ≤ 15 * (initial M).card := by
  have hg := Nat.gcd_dvd_right M 15
  have hpos := Nat.pos_of_dvd_of_pos hg (by decide)
  let : NeZero (M.gcd 15) := ⟨hpos.ne'⟩
  have h := periodic_count (F := (univ : Finset (ZMod M))) (d := 1)
    (by intro x y; simp) (Nat.gcd_dvd_left M 15) (by simp) (coprimeClasses (M.gcd 15))
  rw [univ_inter, ← initial_eq, card_univ, ZMod.card] at h
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [mul_left_comm _ 15, h, ← mul_assoc 15, mul_left_comm _ 8, ← mul_assoc 8]
  exact Nat.mul_le_mul_right _ (coprimeClasses_bound hg)

end EvenCubes.Marking
