module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Card

/-! Growth of translated subset sums by shifts outside the factorial torsion. -/

public section
namespace UniformCount
open Finset

/-- A set containing both a small nonempty set and its translate must grow.
Otherwise translation permutes the set, so summing would give `B.card • a = 0`. -/
theorem shift_growth_step {G : Type} [AddCommGroup G] {m : ℕ} {a : G}
    (ha : (m - 1).factorial • a ≠ 0) {B C : Finset G} (hB : B.Nonempty)
    (hsmall : B.card < m) (hBC : B ⊆ C) (hshift : ∀ x ∈ B, x + a ∈ C) :
    B.card < C.card := by
  classical
  by_contra! h
  obtain rfl := eq_of_subset_of_card_le hBC h
  have hperm : B.image (· + a) = B := eq_of_subset_of_card_le
    (image_subset_iff.mpr hshift) (card_image_of_injective _ (add_left_injective a)).ge
  have he := sum_image (s := B) (f := fun x => x) (add_left_injective a).injOn
  rw [hperm, sum_add_distrib, sum_const] at he
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (card_pos.mpr hB) (Nat.le_sub_one_of_lt hsmall)
  apply ha
  rw [ht, mul_nsmul, add_eq_left.mp he.symm, nsmul_zero]

/-- A translate of the subset sums of `m` shifts outside the `(m-1)!`-torsion
contains at least `m` distinct elements. -/
theorem shift_growth {G : Type} [AddCommGroup G] {m : ℕ} (hm : 1 ≤ m)
    (a : Fin m → G) (ha : ∀ i, (m - 1).factorial • a i ≠ 0)
    (z : G) (A : Finset G) (hA : ∀ s : Finset (Fin m), z + ∑ i ∈ s, a i ∈ A) :
    m ≤ A.card := by
  classical
  let f := fun t : Finset (Fin m) => z + ∑ i ∈ t, a i
  let B := fun s : Finset (Fin m) => s.powerset.image f
  have grow (s : Finset (Fin m)) : min (s.card + 1) m ≤ (B s).card := by
    induction s using Finset.induction_on with
    | empty => simp [B, hm]
    | @insert i s hi ih =>
      have hsub : B s ⊆ B (insert i s) :=
        image_mono f (powerset_mono.mpr (subset_insert i s))
      by_cases h : (B s).card < m
      · have hlt : (B s).card < (B (insert i s)).card := by
          refine shift_growth_step (ha i) ((powerset_nonempty s).image f) h hsub ?_
          intro x hx
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
          have hts := mem_powerset.mp ht
          refine mem_image.mpr ⟨insert i t, mem_powerset.mpr (insert_subset_insert i hts), ?_⟩
          simp only [f, sum_insert (fun hit => hi (hts hit)), ← add_assoc, add_right_comm z (a i)]
        rw [card_insert_of_notMem hi]
        omega
      · exact (min_le_right _ _).trans ((le_of_not_gt h).trans (card_le_card hsub))
  have hsub : B univ ⊆ A := image_subset_iff.mpr fun t _ => hA t
  simpa using (grow univ).trans (card_le_card hsub)

end UniformCount
