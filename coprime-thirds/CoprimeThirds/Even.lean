module

public import CoprimeThirds.Core

/-! # The even upper bound

Translate the odd labels in a free set by a fixed odd member. Every
translated label is even, and an overlap with the occupied even
labels requires a common odd prime factor. The intersection estimate
chooses a translate with at most the allowed number of overlaps.
-/

@[expose] public section

namespace CoprimeThirds
open Finset

variable {n : ℕ} [NeZero n] {A : Finset (ZMod n)}

private lemma multiples_count {p : ℕ} [NeZero p] (hp : p ∣ n)
    (hs : ∀ z ∈ A, p ∣ z.val) : A.card ≤ n / p := by
  rw [← card_cast_fiber hp 0]
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, by
    rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
    exact hs z hz⟩

private lemma odd_label {x : ZMod n} : x ∈ odds n ↔ ¬ 2 ∣ x.val := by
  simp [odds]

lemma translate_odd (he : 2 ∣ n) (h : Free A) {x : ZMod n}
    (hx : x ∈ A ∩ odds n) :
    #A ≤ n / 2 + #((A ∩ odds n).filter fun y => ¬ Nat.Coprime (x.val.gcd y.val) n) := by
  let Y := A ∩ odds n
  let E := A \ Y
  let T := Y.image (x + ·)
  let D := Y.filter fun y => ¬ Nat.Coprime (x.val.gcd y.val) n
  have hY : Y ⊆ A := inter_subset_left
  have hcard : #(E ∪ T) + #(E ∩ T) = #A := by
    rw [card_union_add_card_inter, show #T = #Y from
      card_image_of_injective _ (add_right_injective x)]
    exact card_sdiff_add_card_eq_card hY
  have hU : #(E ∪ T) ≤ n / 2 := by
    apply multiples_count he
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨ha,hy⟩ := mem_sdiff.mp hz
      by_contra ho
      exact hy (mem_inter.mpr ⟨ha,odd_label.mpr ho⟩)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      have hxo := odd_label.mp (mem_inter.mp hx).2
      have hyo := odd_label.mp (mem_inter.mp hy).2
      rw [ZMod.val_add, Nat.dvd_mod_iff he]
      omega
  have hI : E ∩ T ⊆ D.image (x + ·) := by
    intro z hz
    obtain ⟨he,hzT⟩ := mem_inter.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hzT
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,
      h x (hY hx) y (hY hy) (mem_sdiff.mp he).1⟩)
  exact hcard.symm.le.trans (Nat.add_le_add hU ((card_le_card hI).trans card_image_le))

/-- The upper bound at even order does not require symmetry. -/
theorem even_upper {n : ℕ} [NeZero n] (he : 2 ∣ n)
    {A : Finset (ZMod n)} (h : Free A) : A.card ≤ bound n := by
  rw [bound, ite_eq_left he]
  by_cases hy : (A ∩ odds n).Nonempty
  · split
    next hP =>
      obtain ⟨x,hx,hcount,_⟩ := small_intersection he hP _ inter_subset_right hy
      exact (translate_odd he h hx).trans (Nat.add_le_add_left hcount _)
    next hP =>
      obtain ⟨x,hx⟩ := hy
      have hzero : #((A ∩ odds n).filter fun y => ¬ Nat.Coprime (x.val.gcd y.val) n) = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨p,hp,hxy,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp (mem_filter.mp hy).2
        have hp2 : p ≠ 2 := by
          rintro rfl
          exact odd_label.mp (mem_inter.mp hx).2 (Nat.dvd_gcd_iff.mp hxy).1
        exact hP ⟨p,mem_erase.mpr ⟨hp2,hp.mem_primeFactors hpn (NeZero.ne n)⟩⟩
      simpa only [hzero,Nat.add_zero] using translate_odd he h hx
  · have hhalf : A.card ≤ n / 2 := by
      apply multiples_count he
      intro x hx
      by_contra ho
      exact hy ⟨x,mem_inter.mpr ⟨hx,odd_label.mpr ho⟩⟩
    split
    · exact hhalf.trans (Nat.le_add_right ..)
    · exact hhalf

end CoprimeThirds
