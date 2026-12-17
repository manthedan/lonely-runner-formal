module

public import Mathlib

/-!
# Counting marked classes (§6)

At each stage a class is counted if it belongs to the first event. Only
classes in the second event can be counted by a later test. The hypotheses
concern conditional counts, so the bound also works for empty populations
and repeated tests. For residue tests, independence follows by translating
the fibres of the next reduction map within the current population.
-/

@[expose] public section

namespace OddCubes.Marking

open Finset

section Counting

variable {α : Type*} [DecidableEq α]

/-- First components are the nonunit events, second components the allowed
shifts. The initial population already avoids three and five. -/
def covered (F : Finset α) : List (Finset α × Finset α) → Finset α
  | [] => ∅
  | (B, D) :: rest => (F ∩ B) ∪ covered (F ∩ D) rest

/-- Bounds on each event after conditioning on all preceding shift tests. -/
def Conditional (F : Finset α) : List (Finset α × Finset α) → Prop
  | [] => True
  | (B, D) :: rest =>
    6 * (F ∩ B).card ≤ F.card ∧ 11 * (F ∩ D).card ≤ 4 * F.card ∧ Conditional (F ∩ D) rest

variable {F : Finset α} {tests : List (Finset α × Finset α)}

/-- The geometric estimate, in a form avoiding division and infinite sums. -/
theorem covered_bound (h : Conditional F tests) : 42 * (covered F tests).card ≤ 11 * F.card := by
  induction tests generalizing F with
  | nil => simp [covered]
  | cons t rest ih =>
    obtain ⟨B, D⟩ := t
    rw [Conditional] at h
    obtain ⟨hb, hd, hr⟩ := h
    rw [covered]
    have := card_union_le (F ∩ B) (covered (F ∩ D) rest)
    specialize ih hr
    omega

theorem marked_bound {marked : Finset α} (h : Conditional F tests)
    (hm : marked ⊆ covered F tests) : 42 * marked.card ≤ 11 * F.card :=
  le_trans (Nat.mul_le_mul_left _ (card_le_card hm)) (covered_bound h)

end Counting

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

/-- An unconditional proportion bound passes unchanged through every earlier
test when the new modulus is coprime to their product. -/
theorem periodic_bound (hF : Periodic F d) (hq : q ∣ M) (hc : d.Coprime q)
    {E : Finset (ZMod q)} {a b : ℕ} (hE : a * E.card ≤ b * q) :
    a * (F ∩ lift E).card ≤ b * F.card := by
  have hpos := Nat.pos_of_dvd_of_pos hq (NeZero.pos M)
  let : NeZero q := ⟨hpos.ne'⟩
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = (a * E.card) * F.card := by
      rw [mul_left_comm q a, periodic_count hF hq hc E, mul_assoc]
    _ ≤ (b * q) * F.card := Nat.mul_le_mul_right _ hE
    _ = _ := by ac_rfl

/-- The current product `d` includes the modulus of the original conditioning.
The first test of each pair must have relative size at most 1/6, the second
at most 4/11, measured in the smaller residue space. -/
def CoprimeTests (d : ℕ) : List (Finset (ZMod M) × Finset (ZMod M)) → Prop
  | [] => True
  | (B, D) :: rest =>
    ∃ q : ℕ, q ∣ M ∧ d.Coprime q ∧ ∃ X Y : Finset (ZMod q),
      B = lift X ∧ D = lift Y ∧ 6 * X.card ≤ q ∧ 11 * Y.card ≤ 4 * q ∧
      CoprimeTests (d * q) rest

variable {tests : List (Finset (ZMod M) × Finset (ZMod M))}

theorem CoprimeTests.conditional (ht : CoprimeTests d tests) (hF : Periodic F d) :
    Conditional F tests := by
  induction tests generalizing d F with
  | nil => trivial
  | cons t rest ih =>
    obtain ⟨B, D⟩ := t
    rw [CoprimeTests] at ht
    obtain ⟨q, hq, hc, X, Y, rfl, rfl, hx, hy, hr⟩ := ht
    rw [Conditional]
    refine ⟨?_, periodic_bound hF hq hc hy, ih hr (hF.inter (periodic_lift hq Y))⟩
    simpa using periodic_bound hF hq hc (b := 1) (E := X) (a := 6) (by simpa using hx)

/-- The marked-class bound with the CRT hypotheses of §6. -/
theorem CoprimeTests.marked_bound (ht : CoprimeTests d tests) (hF : Periodic F d)
    {marked : Finset (ZMod M)} (hm : marked ⊆ covered F tests) :
    42 * marked.card ≤ 11 * F.card := Marking.marked_bound (ht.conditional hF) hm

/-- Local data from a marking. The time `τ` can be shared by a class and
its negative. Both are included in the condition on earlier classes. -/
def LocalTests (A : Finset (ZMod M)) (τ : ZMod M → ℕ) : Prop :=
  ∀ x ∈ A, ∃ q : ℕ, q ∣ M ∧ q ∣ x.val ∧ 1 < q ∧ ∃ B D : Finset (ZMod q),
    6 * B.card ≤ q ∧ 11 * D.card ≤ 4 * q ∧ (∀ a ∈ D, IsUnit a) ∧
    ∀ y ∈ A, τ y ≤ τ x → y ∈ lift B ∨ y ∈ lift D

variable {A : Finset (ZMod M)} {τ : ZMod M → ℕ}

/-- Construct the list in §6 by choosing a latest remaining class.
Every retained class is coprime to the enlarged product of moduli. -/
theorem LocalTests.extract (ha : LocalTests A τ) (hf : A ⊆ F)
    (hc : ∀ y ∈ A, d.Coprime y.val) :
    ∃ tests, CoprimeTests d tests ∧ A ⊆ covered F tests := by
  induction A using Finset.strongInductionOn generalizing d F with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact ⟨[], by trivial, empty_subset _⟩
    obtain ⟨x, hx, ht⟩ := A.exists_max_image τ hA
    obtain ⟨q, hq, hqx, hgt, B, D, hb, hd, hu, hy⟩ := ha x hx
    have hdq := Nat.Coprime.of_dvd_right hqx (hc x hx)
    have hunit (y : ZMod M) (h : y ∈ lift D) : q.Coprime y.val := by
      rw [Nat.coprime_comm, ← ZMod.isUnit_iff_coprime, ZMod.natCast_val]
      exact hu _ (mem_lift.mp h)
    have hsub : A ∩ lift D ⊂ A := by
      refine ⟨inter_subset_left, fun h ↦ ?_⟩
      have he := Nat.eq_one_of_dvd_coprimes (hunit x (mem_inter.mp (h hx)).2) (dvd_refl q) hqx
      omega
    have hsmall : LocalTests (A ∩ lift D) τ := by
      intro y hy'
      obtain ⟨p, hp, hpy, hgt', B', D', hb', hd', hu', hz⟩ := ha y (mem_inter.mp hy').1
      exact ⟨p, hp, hpy, hgt', B', D', hb', hd', hu', fun z h ↦ hz z (mem_inter.mp h).1⟩
    have hcop : ∀ y ∈ A ∩ lift D, (d * q).Coprime y.val := by
      intro y h
      obtain ⟨ha', hd'⟩ := mem_inter.mp h
      exact (hc y ha').mul_left (hunit y hd')
    obtain ⟨ts, hts, hcov⟩ := ih _ hsub hsmall (inter_subset_inter hf (Subset.refl _)) hcop
    refine ⟨(lift B, lift D) :: ts, ?_, ?_⟩
    · rw [CoprimeTests]
      exact ⟨q, hq, hdq, B, D, rfl, rfl, hb, hd, hts⟩
    · rw [covered]
      intro y h
      rcases hy y h (ht y h) with hB | hD
      · exact mem_union_left _ (mem_inter.mpr ⟨hf h, hB⟩)
      · exact mem_union_right _ (hcov (mem_inter.mpr ⟨h, hD⟩))

/-- The full counting argument from the chronological restrictions. -/
theorem LocalTests.marked_bound (ha : LocalTests A τ) (hf : A ⊆ F)
    (hc : ∀ y ∈ A, d.Coprime y.val) (hF : Periodic F d) :
    42 * A.card ≤ 11 * F.card := by
  obtain ⟨ts, hts, hcov⟩ := ha.extract hf hc
  exact hts.marked_bound hF hcov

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

theorem LocalTests.initial_bound (ha : LocalTests A τ) (hf : A ⊆ initial M) :
    42 * A.card ≤ 11 * (initial M).card := by
  let : NeZero (M.gcd 15) := ⟨(Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right M 15) (by decide)).ne'⟩
  refine ha.marked_bound hf (d := M.gcd 15) (fun _ hy ↦ (mem_filter.mp (hf hy)).2) ?_
  rw [initial_eq]
  exact periodic_lift (Nat.gcd_dvd_left M 15) _

/-- Combining Lemma 2 with the marked-class bound leaves strictly more
than one third of all classes eligible and unmarked. -/
theorem LocalTests.unmarked {E : Finset (ZMod M)} (ha : LocalTests A τ)
    (hf : A ⊆ initial M) (he : 899 * (initial M).card ≤ 1000 * E.card) :
    M < 3 * (E \ A).card := by
  have hu := Marking.initial_bound (M := M)
  have hm := ha.initial_bound hf
  have h := le_card_sdiff A E
  have := NeZero.pos M
  omega

end OddCubes.Marking
