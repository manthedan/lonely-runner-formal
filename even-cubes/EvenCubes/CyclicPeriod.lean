module

public import EvenCubes.CyclicLifts
public import EvenCubes.Periods

/-! # The cosets counted by Kneser's theorem in a cyclic row

If the full period has index q, its cosets are the fibers of reduction
modulo q. In particular, saturation counts each occupied lift exactly
once, including for a translated output row.
-/

@[expose] public section

namespace EvenCubes.Cyclic
open Finset Kneser
open scoped Pointwise

variable {q k : ℕ} [NeZero k] {A P : Finset (ZMod k)}

/-- Every period is killed by multiplication by the period size. -/
private theorem period_annihilates {x : ZMod k} (hx : x ∈ period P) :
    #(period P) • x = 0 := by
  let H : AddSubgroup (ZMod k) :=
    { carrier := ↑(period P)
      add_mem' := fun ha hb => period_add ha hb
      zero_mem' := zero_period P
      neg_mem' := fun ha => period_neg ha }
  have hcard : Nat.card H = #(period P) := by
    change Nat.card ↥(period P) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  let z : H := ⟨x, hx⟩
  rw [← hcard]
  exact congrArg H.subtype (addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard z))

private theorem cast_period (hk : k = q * #(period P)) {x : ZMod k} (hx : x ∈ period P) :
    (x.cast : ZMod q) = 0 := by
  have hc := period_annihilates hx
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hc
  have he : #(period P) * q ∣ #(period P) * x.val := (Nat.mul_comm _ _ |>.trans hk.symm).dvd.trans hc
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left (card_pos.mpr ⟨_, zero_period P⟩) he

/-- A fixed fiber is a coset. -/
private theorem cast_coset (hk : k = q * #(period P)) (x : ZMod k) :
    ({x} : Finset (ZMod k)) + period P =
      univ.filter (fun y : ZMod k => (y.cast : ZMod q) = x.cast) := by
  have hd : q ∣ k := ⟨_, hk⟩
  refine eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    have he := cast_period hk (in_coset.mp hy)
    rw [ZMod.cast_sub hd, sub_eq_zero] at he
    exact mem_filter.mpr ⟨mem_univ _, he⟩
  · let : NeZero #(period P) := ⟨(card_pos.mpr ⟨_,zero_period P⟩).ne'⟩
    rw [card_singleton_add]
    apply le_trans (b := #(univ.image (fun r => x + steps hk r)))
    · apply card_le_card
      intro y hy
      obtain ⟨r,hr⟩ := exists_steps hk (y-x)
        (by rw [ZMod.cast_sub hd, (mem_filter.mp hy).2, sub_self])
      exact mem_image.mpr ⟨r,mem_univ _,by rw [hr, add_sub_cancel]⟩
    · simpa only [card_univ, ZMod.card] using
        (card_image_le (f := fun r => x + steps hk r) (s := univ))

/-- Saturation by the full period, counted by distinct reductions. -/
theorem card_period_add (hk : k = q * #(period P)) (A : Finset (ZMod k)) :
    #(A + period P) = #(A.image (ZMod.cast : ZMod k → ZMod q)) * #(period P) := by
  let f : ZMod k → ZMod q := ZMod.cast
  have hd : q ∣ k := ⟨_, hk⟩
  have hf : Set.MapsTo f (A + period P : Finset (ZMod k)) (A.image f : Finset _) := by
    intro y hy
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_add.mp hy
    refine mem_image.mpr ⟨x,hx,?_⟩
    simp only [f,ZMod.cast_add hd,cast_period hk ht,add_zero]
  rw [card_eq_sum_card_fiberwise hf]
  suffices ∀ i ∈ A.image f, #((A + period P).filter fun x => f x = i) = #(period P) by
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  rw [← card_singleton_add x (period P)]
  congr 1
  apply Subset.antisymm
  · rw [cast_coset hk x]
    exact filter_subset_filter _ (subset_univ _)
  · intro y hy
    refine mem_filter.mpr ⟨add_subset_add_right (singleton_subset_iff.mpr hx) hy, ?_⟩
    rw [cast_coset hk x] at hy
    exact (mem_filter.mp hy).2

end EvenCubes.Cyclic
