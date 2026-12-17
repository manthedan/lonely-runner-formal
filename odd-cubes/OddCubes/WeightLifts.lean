module

public import OddCubes.Cyclic
public import OddCubes.WeightDefs

/-! # Summing the normalized hole and deletion counts

A row can be indexed by the orbit of the current translation or by the
second CRT coordinate at an earlier marking. In both cases the exact sums
of the refined counts recover the original row counts.
-/

@[expose] public section
namespace OddCubes.Counts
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

private theorem sum_base (E : Finset (ZMod M)) :
    ∑ j, base E (l j) = q * base E i := by
  unfold base
  rw [← sum_div, ← mul_sum, ← Nat.cast_sum, hl.sum_card E (ZMod.cast : ZMod M → ZMod (g*q))]
  have he (r : ZMod M) : ((r.cast : ZMod (g*q)).cast : ZMod g) = r.cast := by
    rw [ZMod.cast_eq_val r, ZMod.cast_natCast (dvd_mul_right g q), ZMod.natCast_val]
  simp only [he, Nat.cast_mul]
  ring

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

private theorem crt_apply (hgd : g.Coprime d) (r : ZMod (g*d)) :
    ZMod.chineseRemainder hgd r = (r.cast,r.cast) := by
  rw [← ZMod.natCast_zmod_val r, map_natCast, ZMod.cast_natCast (dvd_mul_right g d),
    ZMod.cast_natCast (dvd_mul_left d g)]
  rfl

private theorem crt_fiber (hgd : g.Coprime d) (i : ZMod g) :
    Fiber i (fun j => (ZMod.chineseRemainder hgd).symm (i,j)) := by
  let t := ZMod.chineseRemainder hgd
  refine ⟨fun a b he => (Prod.mk.inj (t.symm.injective he)).2,?_,?_⟩
  · intro j
    exact congrArg Prod.fst ((crt_apply hgd _).symm.trans (t.apply_symm_apply (i,j)))
  · intro s hs
    refine ⟨s.cast, t.injective ?_⟩
    rw [t.apply_symm_apply, crt_apply, hs]

/-- For coprime row orders the earlier link has a fixed second coordinate
along each shift. The CRT indexing recovers the current profile's hole
weights, and the earlier link's deletion weights, by averaging. -/
theorem earlier_lifts {y : ℕ} {f : ZMod g → ℝ} {S : Finset (ZMod d)}
    (hgd : g.Coprime d) (hdy : d ∣ y) (hu : IsUnit (y : ZMod g)) (hs : 2 * #S ≤ d)
    (hh : ∀ r : ZMod (g*d), 0 ≤ H n x A κ (base E) r)
    (hc : ∀ r : ZMod (g*d), 0 ≤ C n x D r)
    (hm : ∀ r : ZMod (g*d), (r.cast : ZMod d) ∉ S →
      1 ≤ H n x A κ (base E) r + H n x A κ (base E) (r + (y : ZMod (g*d))) + C n x D r)
    (ht : ∑ i : ZMod g, C n x D i ≤ 2 * κ * g)
    (hf : ∀ i, f i ≤ max (1 - 2 * H n x A κ (base E) i) 0) :
    (y : ZMod g) ∈ shifts f (4 * κ) := by
  let t := ZMod.chineseRemainder hgd
  have hw : EarlierWeights S (y : ZMod g)
      (fun ij => H n x A κ (base E) (t.symm ij)) (fun ij => C n x D (t.symm ij)) := by
    refine ⟨hs,fun _ => hh _,fun _ => hc _,?_⟩
    intro i j hj
    have he : ((t.symm (i,j)).cast : ZMod d) = j :=
      congrArg Prod.snd ((crt_apply hgd _).symm.trans (t.apply_symm_apply (i,j)))
    have hy : t.symm (i+y,j) = t.symm (i,j) + (y : ZMod (g*d)) := by
      apply t.injective
      rw [map_add, t.apply_symm_apply, t.apply_symm_apply, map_natCast]
      change (i + y,j) = (i,j) + ((y : ZMod g),(y : ZMod d))
      simp only [Prod.mk_add_mk, (ZMod.natCast_eq_zero_iff ..).mpr hdy, add_zero]
    rw [hy]
    exact hm _ (by rwa [he])
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  apply hw.mem_shifts hu _ hf
  · apply le_trans _ ht
    refine sum_le_sum fun i _ => le_of_eq ?_
    unfold liftAverage
    rw [(crt_fiber hgd i).sum_C, mul_div_cancel_left₀ _ hd]
  · intro i
    unfold liftAverage
    rw [(crt_fiber hgd i).sum_H n x A κ ((crt_fiber hgd i).sum_base E), mul_div_cancel_left₀ _ hd]

end OddCubes.Counts
