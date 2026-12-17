module

public import CoprimeThirds.Definitions

/-! # Selecting complementary subset sizes in odd degree

A pair of complementary sizes requires only one set stabilizer. Choose
the smaller member of each pair outside the omitted symmetric set.
-/

@[expose] public section

namespace CoprimeThirds
open Finset
open scoped Pointwise

def selected {n : ℕ} (A : Finset (ZMod n)) : Finset ℕ :=
  (Finset.Ioc 0 (n/2)).filter fun k : ℕ => (k : ZMod n) ∉ A

private lemma lower_half {n : ℕ} [NeZero n] (ho : Odd n)
    {R : Finset (ZMod n)} (hs : Symmetric R) (hz : 0 ∉ R) :
    2 * (R.filter fun x => x.val ≤ n/2).card = R.card := by
  let L := R.filter fun x => x.val ≤ n/2
  have flip (x : ZMod n) (hx : x ∈ R) : (-x).val = n - x.val := by
    let : NeZero x := ⟨by rintro rfl; exact hz hx⟩
    exact ZMod.val_neg_of_ne_zero x
  have hd : Disjoint L (-L) := by
    apply disjoint_left.mpr
    intro x hx hn
    obtain ⟨y,hy,rfl⟩ := mem_neg.mp hn
    have hxl := (mem_filter.mp hx).2
    obtain ⟨hyR,hyl⟩ := mem_filter.mp hy
    rw [flip _ hyR] at hxl
    rw [Nat.odd_iff] at ho
    omega
  have he : R = L ∪ -L := by
    ext x
    constructor
    · intro hx
      by_cases hle : x.val ≤ n/2
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,hle⟩)
      · exact mem_union_right _ (mem_neg.mpr ⟨-x,
          mem_filter.mpr ⟨hs x hx,by rw [flip _ hx]; omega⟩,neg_neg x⟩)
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · exact (mem_filter.mp hx).1
      · obtain ⟨y,hy,rfl⟩ := mem_neg.mp hx
        exact hs y (mem_filter.mp hy).1
  change 2 * L.card = R.card
  rw [he,card_union_of_disjoint hd,card_neg,two_mul]

theorem selected_count {n : ℕ} [NeZero n] (ho : Odd n)
    {A : Finset (ZMod n)} (hs : Symmetric A) (hz : 0 ∉ A) :
    2 * (selected A).card + A.card + 1 = n := by
  let R := univ \ insert 0 A
  have memR (x : ZMod n) : x ∈ R ↔ x ≠ 0 ∧ x ∉ A := by simp [R]
  have hr : Symmetric R := by
    intro x hx
    obtain ⟨hx0,hxA⟩ := (memR x).mp hx
    exact (memR _).mpr ⟨neg_ne_zero.mpr hx0,fun h => hxA (by simpa using hs _ h)⟩
  have hr0 : 0 ∉ R := fun h => ((memR _).mp h).1 rfl
  have hc : (selected A).card = (R.filter fun x => x.val ≤ n/2).card := by
    refine card_bij' (fun k _ => (k : ZMod n)) (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hkI,hkA⟩ := mem_filter.mp hk
      obtain ⟨hp,hle⟩ := mem_Ioc.mp hkI
      have he := ZMod.val_natCast_of_lt (show k < n by omega)
      exact mem_filter.mpr ⟨(memR _).mpr ⟨ZMod.val_pos.mp (he.symm ▸ hp),hkA⟩,
        he.le.trans hle⟩
    · intro x hx
      obtain ⟨hrx,hle⟩ := mem_filter.mp hx
      obtain ⟨hx0,hxA⟩ := (memR x).mp hrx
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ZMod.val_pos.mpr hx0,hle⟩,by simpa using hxA⟩
    · intro k hk
      obtain ⟨hp,hle⟩ := mem_Ioc.mp (mem_filter.mp hk).1
      exact ZMod.val_natCast_of_lt (by omega)
    · exact fun x _ => ZMod.natCast_zmod_val x
  rw [hc,lower_half ho hr hr0,add_assoc,← card_insert_of_notMem hz]
  rw [show R = univ \ insert 0 A by rfl,card_sdiff_add_card_eq_card (subset_univ _),
    card_univ,ZMod.card]

theorem selected_part {n : ℕ} [NeZero n] {A : Finset (ZMod n)} (hs : Symmetric A)
    {s a : Multiset ℕ} (ht : s.sum = n) (ha : a ≤ s) (hp : 0 < a.sum)
    (hl : a.sum < n) (h : (a.sum : ZMod n) ∉ A) :
    ∃ b ≤ s, b.sum ∈ selected A := by
  by_cases hle : a.sum ≤ n/2
  · exact ⟨a,ha,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,hle⟩,h⟩⟩
  obtain ⟨b,rfl⟩ := Multiset.le_iff_exists_add.mp ha
  rw [Multiset.sum_add] at ht
  refine ⟨b,Multiset.le_add_left ..,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩⟩
  rw [show b.sum = n - a.sum by omega,Nat.cast_sub hl.le,ZMod.natCast_self,zero_sub]
  exact fun hx => h (by simpa using hs _ hx)

end CoprimeThirds
