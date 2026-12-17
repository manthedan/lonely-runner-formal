module

public import CoprimeThirds.Even

/-! # Alternation at equality

Translate by an occupied label. A point in both copies must come from
a nonprimitive pair. At equality in this overlap bound the two copies
fill the whole group. Along a primitive progression, membership then
alternates, giving every second point of the progression.
-/

@[expose] public section
namespace CoprimeThirds.EvenEquality
open Finset

variable {n : ℕ} [NeZero n] {A : Finset (ZMod n)} {z : ZMod n}

lemma fill (hf : Free A) (hz : z ∈ A) (B : Finset (ZMod n))
    (hb : ∀ x : ZMod n, ¬ Nat.Coprime (z.val.gcd x.val) n → x ∈ B)
    (hcard : n + #B ≤ 2 * #A) :
    ∀ y : ZMod n, y ∉ A → z + y ∈ A := by
  let T := A.image (· - z)
  have hi : A ∩ T ⊆ B := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    apply hb
    exact hf z hz _ hx (by rwa [add_sub_cancel])
  have hc := card_union_add_card_inter A T
  have ht : #T = #A := card_image_of_injective _ sub_left_injective
  have hu : A ∪ T = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,ZMod.card]
    have := card_le_card hi
    omega
  intro y hy
  have hmem : y ∈ A ∪ T := hu.symm ▸ mem_univ _
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ((mem_union.mp hmem).resolve_left hy)
  rwa [add_sub_cancel]

lemma orbit (hf : Free A) (hz : z ∈ A)
    (hfill : ∀ y : ZMod n, y ∉ A → z + y ∈ A)
    {y : ZMod n} (hy : y ∈ A) (hcop : Nat.Coprime (z.val.gcd y.val) n) (k : ℕ) :
    y + 2 * z * k ∈ A := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    have hc : Nat.Coprime (z.val.gcd (y + 2 * z * k).val) n := by
      apply Nat.coprime_of_dvd
      intro p hp hd hn
      obtain ⟨hzp,hyp⟩ := Nat.dvd_gcd_iff.mp hd
      have hmul : p ∣ (2 * z * k).val := by
        rw [ZMod.val_mul, Nat.dvd_mod_iff hn]
        apply dvd_mul_of_dvd_left
        rw [ZMod.val_mul, Nat.dvd_mod_iff hn]
        exact dvd_mul_of_dvd_right hzp _
      rw [ZMod.val_add, Nat.dvd_mod_iff hn] at hyp
      have hy' : p ∣ y.val := (Nat.dvd_add_iff_left hmul).mpr hyp
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Nat.dvd_gcd hzp hy',hn⟩ hcop
    rw [show y + 2 * z * (↑(k+1 : ℕ)) = z + (z + (y + 2 * z * k)) by push_cast; ring]
    exact hfill _ (fun h => hf z hz _ ih h hc)

lemma no_unit (hf : Free A) (hc : n < 2 * #A) {u : ZMod n} (hu : u.val.Coprime n) :
    u ∉ A := by
  intro h
  have hbound : #(A ∪ A.image (u + ·)) ≤ n := by
    simpa only [card_univ,ZMod.card] using card_le_card (subset_univ (A ∪ A.image (u + ·)))
  have hd : Disjoint A (A.image (u + ·)) := by
    apply disjoint_left.mpr
    intro x hx hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    exact hf _ h _ hy hx (hu.of_dvd_left (Nat.gcd_dvd_left ..))
  rw [card_union_of_disjoint hd, card_image_of_injective _ (add_right_injective u)] at hbound
  omega

lemma unit_representative {m : ℕ} (hd : m ∣ n) {y : ZMod n}
    (hc : y.val.Coprime m) :
    ∃ k : ℕ, (y + (m : ZMod n) * k).val.Coprime n := by
  have hunit := (ZMod.isUnit_iff_coprime _ _).mpr hc
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hd hunit.unit
  have he : ZMod.castHom hd (ZMod m) (u : ZMod n) = ZMod.castHom hd (ZMod m) y := by
    change (ZMod.unitsMap hd u : ZMod m) = _
    rw [hu,hunit.unit_spec,ZMod.castHom_apply,ZMod.cast_eq_val]
  have he' : ZMod.castHom hd (ZMod m) ((u : ZMod n) - y) = 0 := by
    rw [map_sub,he,sub_self]
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff] at he'
  obtain ⟨k,hk⟩ := he'
  have hk' := congrArg (Nat.cast (R := ZMod n)) hk
  rw [ZMod.natCast_zmod_val, Nat.cast_mul] at hk'
  exact ⟨k,by rw [← hk',add_sub_cancel]; exact ZMod.val_coe_unit_coprime u⟩

end CoprimeThirds.EvenEquality
