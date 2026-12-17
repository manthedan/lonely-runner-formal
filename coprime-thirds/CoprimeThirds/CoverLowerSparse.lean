module

public import CoprimeThirds.CoverLower
public import CoprimeThirds.CoverLowerCount

/-! # Primitive sums of missing labels are sparse

If the two input residues add past the end of the interval, negate
both before forming a three-part partition. Thus each candidate
multiset accounts for at most eighteen ordered pairs. This gives a
uniform bound of 54 n √n without a divisor-function asymptotic.
-/

@[expose] public section
namespace CoprimeThirds.CoverLower
open Finset

variable {n : ℕ} [NeZero n] {C : Finset (Subgroup (alternatingGroup (Fin n)))}

private def labels (n : ℕ) (s : Multiset ℕ) : Finset (ZMod n × ZMod n) :=
  let T := s.toFinset.image (Nat.cast (R := ZMod n))
  (T ×ˢ T) ∪ (T ×ˢ T).image (fun u => (-u.1,-u.2))

omit [NeZero n] in
private lemma labels_bound {s : Multiset ℕ} (hs : s ∈ candidates n) :
    #(labels n s) ≤ 18 := by
  let T := s.toFinset.image (Nat.cast (R := ZMod n))
  have hc : #T ≤ 3 := card_image_le.trans (s.toFinset_card_le.trans_eq (candidate_size hs))
  have hp : #(T ×ˢ T) ≤ 9 := by
    rw [card_product]
    exact Nat.mul_le_mul hc hc
  exact (card_union_le ..).trans (Nat.add_le_add hp (card_image_le.trans hp))

private lemma lift_pair (classification : PrimitiveTypes) (hn : 36 < n)
    (ho : Odd n) (hC : NormalCover C) {x y : ZMod n}
    (hx : x ∈ missed C) (hy : y ∈ missed C) (hz : x+y ∈ missed C)
    (hc : Nat.Coprime (x.val.gcd y.val) n) (hlt : x.val + y.val < n) :
    ∃ s ∈ candidates n, (x,y) ∈ labels n s ∧ (-x,-y) ∈ labels n s := by
  let z := -(x+y)
  have hz' := symmetric C _ hz
  have : NeZero (x+y) := ⟨fun he => zero_not_mem C (he ▸ hz)⟩
  have hs : x.val + y.val + z.val = n := by
    unfold z
    rw [ZMod.val_neg_of_ne_zero,ZMod.val_add_of_lt hlt]
    omega
  let s : Multiset ℕ := {x.val,y.val,z.val}
  have hp : ∀ i ∈ s, 0 < i := by
    have hu (u : ZMod n) (hu : u ∈ missed C) : 0 < u.val :=
      ZMod.val_pos.mpr fun he => zero_not_mem C (he ▸ hu)
    simpa [s] using And.intro (hu x hx) (And.intro (hu y hy) (hu z hz'))
  have ht := restrict_three classification hn ho hC hs
    (by simpa using hx) (by simpa using hy) (by rw [ZMod.natCast_zmod_val]; exact hz') hc
  have hmem := candidate_mem (s := s) (by simpa [s,add_assoc] using hs) hp (NeZero.ne n) ht
  let T := s.toFinset.image (Nat.cast (R := ZMod n))
  have hxy : (x,y) ∈ T ×ˢ T := mem_product.mpr ⟨mem_image.mpr
    ⟨x.val,by simp [s],ZMod.natCast_zmod_val x⟩,mem_image.mpr
    ⟨y.val,by simp [s],ZMod.natCast_zmod_val y⟩⟩
  exact ⟨s,hmem,mem_union.mpr (.inl hxy),
    mem_union.mpr (.inr (mem_image.mpr ⟨(x,y),hxy,rfl⟩))⟩

private lemma lift_neg {x y : ZMod n} [NeZero x] [NeZero y]
    (hc : Nat.Coprime (x.val.gcd y.val) n) : Nat.Coprime ((-x).val.gcd (-y).val) n := by
  rw [ZMod.val_neg_of_ne_zero,ZMod.val_neg_of_ne_zero]
  apply Nat.coprime_of_dvd
  intro p hp hd hn
  rw [Nat.dvd_gcd_iff,Nat.dvd_sub_iff_right x.val_lt.le hn,
    Nat.dvd_sub_iff_right y.val_lt.le hn,← Nat.dvd_gcd_iff] at hd
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,hn⟩ hc

theorem sparse_count (classification : PrimitiveTypes) (hn : 36 < n)
    (ho : Odd n) (hC : NormalCover C) :
    #(triples (missed C)) ≤ 54 * n.sqrt * n := by
  have hs : triples (missed C) ⊆ (candidates n).biUnion (labels n) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,hz,hc⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    by_cases hlt : x.val + y.val < n
    · obtain ⟨s,hs,hxy,_⟩ := lift_pair classification hn ho hC hx hy hz hc hlt
      exact mem_biUnion.mpr ⟨s,hs,hxy⟩
    have : NeZero x := ⟨fun he => zero_not_mem C (he ▸ hx)⟩
    have : NeZero y := ⟨fun he => zero_not_mem C (he ▸ hy)⟩
    have hneg : (-x).val + (-y).val < n := by
      have hp := ZMod.val_pos.mpr (show x+y ≠ 0 from fun he => zero_not_mem C (he ▸ hz))
      rw [ZMod.val_add_of_le (not_lt.mp hlt)] at hp
      rw [ZMod.val_neg_of_ne_zero,ZMod.val_neg_of_ne_zero]
      have := x.val_lt
      have := y.val_lt
      omega
    have hz' : -x + -y ∈ missed C := by rw [← neg_add]; exact symmetric C _ hz
    obtain ⟨s,hs,_,hxy⟩ := lift_pair classification hn ho hC (symmetric C _ hx)
      (symmetric C _ hy) hz' (lift_neg hc) hneg
    exact mem_biUnion.mpr ⟨s,hs,by simpa using hxy⟩
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun _ h => labels_bound h)).trans
  rw [sum_const,smul_eq_mul]
  linarith only [candidate_bound n]

end CoprimeThirds.CoverLower
