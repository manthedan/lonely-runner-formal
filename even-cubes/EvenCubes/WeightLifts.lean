module

public import EvenCubes.Cyclic
public import EvenCubes.WeightDefs

/-! # Summing the normalized hole and deletion counts

Sum the refined counts along the orbit of translation by n. -/

@[expose] public section
namespace EvenCubes.Counts
open Finset

variable {n x g d q M : ℕ} [NeZero d] [NeZero q] [NeZero M]
    {A Z D : Finset ℕ} {E : Finset (ZMod M)} {κ : ℝ}

/-- A bijective enumeration of the residues above a given row. -/
structure Fiber (i : ZMod g) (l : ZMod q → ZMod (g*q)) : Prop where
  inj : Function.Injective l
  proj : ∀ j, (l j).cast = i
  onto : ∀ r : ZMod (g*q), r.cast = i → ∃ j, l j = r

namespace Fiber

variable {i : ZMod g} {l : ZMod q → ZMod (g*q)} (hl : Fiber i l)
include hl

private theorem mem_range {r : ZMod (g*q)} :
    r ∈ univ.image l ↔ r.cast = i := by
  simp only [mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨j,rfl⟩; exact hl.proj j, hl.onto r⟩

private theorem sum_card {α : Type} (B : Finset α) (f : α → ZMod (g*q)) :
    ∑ j, #({b ∈ B | f b = l j}) = #({b ∈ B | (f b).cast = i}) := by
  rw [← sum_image (f := fun r => #({b ∈ B | f b = r})) hl.inj.injOn,
    sum_card_fiberwise_eq_card_filter]
  simp only [hl.mem_range]

private theorem sum_count (B : Finset ℕ) :
    ∑ j, count B (l j) = count B i := by
  unfold count row
  rw [← Nat.cast_sum]
  simpa only [ZMod.cast_natCast (dvd_mul_right g q)] using
    congrArg (Nat.cast : ℕ → ℝ) (hl.sum_card B Nat.cast)

private theorem sum_C (n x : ℕ) (D : Finset ℕ) :
    ∑ j, C n x D (l j) = q * C n x D i := by
  unfold C
  rw [← sum_div, ← mul_sum, hl.sum_count, Nat.cast_mul]
  ring

private theorem sum_H (n x : ℕ) (A : Finset ℕ) (κ : ℝ)
    {a : ZMod g → ℝ} {b : ZMod (g*q) → ℝ}
    (hab : ∑ j, b (l j) = q * a i) :
    ∑ j, H n x A κ b (l j) = q * H n x A κ a i := by
  unfold H
  rw [sum_add_distrib, ← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum, hl.sum_count,
    hab, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
  ring

private theorem image_eq (Z : Finset ℕ) :
    (univ.filter fun j => l j ∈ Z.image (Nat.cast : ℕ → ZMod (g*q))).image l =
    (row Z i).image (Nat.cast : ℕ → ZMod (g*q)) := by
  ext r
  constructor
  · intro hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    obtain ⟨z,hz,he⟩ := mem_image.mp (mem_filter.mp hj).2
    refine mem_image.mpr ⟨z,mem_row.mpr ⟨hz,?_⟩,he⟩
    rw [← ZMod.cast_natCast (dvd_mul_right g q) z, he, hl.proj]
  · intro hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    obtain ⟨hz,he⟩ := mem_row.mp hz
    obtain ⟨j,hj⟩ := hl.onto (z : ZMod (g*q)) (by rw [ZMod.cast_natCast (dvd_mul_right g q),he])
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨z,hz,hj.symm⟩⟩,hj⟩

end Fiber

variable [NeZero g]

omit [NeZero M] in
/-- Index lifts by repeated translation by n and sum their weights. -/
theorem current_lifts (hgn : g ∣ n) (hn : Nat.gcd n (g*q) = g) (hk : 0 < κ)
    (hh : ∀ r : ZMod (g*q), 0 ≤ H n x A κ (fun r => base E (r.cast : ZMod g)) r)
    (hc : ∀ r : ZMod (g*q), 0 ≤ C n x D r)
    (hm : ∀ r : ZMod (g*q), r ∉ Z.image (Nat.cast : ℕ → ZMod (g*q)) →
      1 ≤ H n x A κ (fun r => base E (r.cast : ZMod g)) r +
        H n x A κ (fun r => base E (r.cast : ZMod g)) (r+(n : ZMod (g*q))) + C n x D r) :
    ∀ i ∈ Z.image (Nat.cast : ℕ → ZMod g),
      0 < linkProfile (H n x A κ (base E)) (C n x D) κ i →
      ∃ (S : Finset (ZMod q)) (h e : ZMod q → ℝ),
        #S = #((row Z i).image (Nat.cast : ℕ → ZMod (g*q))) ∧ LiftWeights S h e ∧
        (q : ℝ) * linkProfile (H n x A κ (base E)) (C n x D) κ i ≤
          q - 2 * ((∑ r, h r) + ∑ r, e r) := by
  intro i hi hpi
  obtain ⟨l,hi',hp,ho,ht⟩ := cyclic_lifts hgn hn i
  have hl : Fiber i l := ⟨hi',hp,ho⟩
  let S := univ.filter fun j => l j ∈ Z.image (Nat.cast : ℕ → ZMod (g*q))
  let b (r : ZMod (g*q)) := base E (r.cast : ZMod g)
  have hs : #S = #((row Z i).image (Nat.cast : ℕ → ZMod (g*q))) := by
    rw [← hl.image_eq Z, card_image_of_injective _ hi']
  refine ⟨S,fun j => H n x A κ b (l j),fun j => C n x D (l j),
    hs,⟨?_,fun j => hh _,fun j => hc _,?_⟩,?_⟩
  · apply card_pos.mp
    rw [hs, card_pos, image_nonempty]
    obtain ⟨v,hv,hvi⟩ := mem_image.mp hi
    exact ⟨v,mem_row.mpr ⟨hv,hvi⟩⟩
  · intro j hj
    rw [ht]
    exact hm _ (fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩))
  · apply linkProfile_lift_bound hk.le hpi _ (hl.sum_C n x D)
    apply hl.sum_H
    simp only [b, hp, sum_const, card_univ, ZMod.card, nsmul_eq_mul]

end EvenCubes.Counts
