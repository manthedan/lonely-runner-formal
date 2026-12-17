module

public import CoprimeThirds.Lift

@[expose] public section
namespace CoprimeThirds.Lift
open Finset

variable {n : ℕ} [NeZero n] (A : Finset (ZMod n))

omit [NeZero n] in
private lemma primitive {v w x y : ℕ} (ho : (v,w) ∈ orientations (13*n) (x,y))
    (hc : Nat.Coprime (v.gcd w) n) :
    Nat.Coprime (Nat.gcd (x : ZMod n).val (y : ZMod n).val) n := by
  by_contra hh
  obtain ⟨p,hp,hg,hn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  rw [Nat.dvd_gcd_iff,ZMod.val_natCast,ZMod.val_natCast,Nat.dvd_mod_iff hn,
    Nat.dvd_mod_iff hn] at hg
  have hm := hn.trans (dvd_mul_left n 13)
  have hx := hg.1
  have hy := hg.2
  have hs := Nat.dvd_add hg.1 hg.2
  have ha := Nat.dvd_sub hm hg.1
  have hb := Nat.dvd_sub hm hg.2
  have hz := Nat.dvd_sub hm hs
  apply Nat.not_coprime_of_dvd_of_dvd hp.one_lt _ hn hc
  simp only [orientations,mem_insert,mem_singleton,Prod.mk.injEq] at ho
  rw [Nat.dvd_gcd_iff]
  rcases ho with h|h|h|h|h|h <;> rw [h.1,h.2] <;> exact ⟨by assumption,by assumption⟩

lemma count : #(testedPairs (13*n) n (labels A)) ≤ 96 * #(triples A) := by
  let U := triples A ×ˢ (range 4 ×ˢ range 4)
  let f : (ZMod n × ZMod n) × ℕ × ℕ → ℕ × ℕ :=
    fun ((a,b),i,j) => (a.val+n*i,b.val+n*j)
  have sub : testedPairs (13*n) n (labels A) ⊆ (U.image f).biUnion (orientations (13*n)) := by
    rintro ⟨v,w⟩ h
    obtain ⟨⟨hv,hw⟩,hs,hc⟩ := mem_testedPairs.mp h
    obtain ⟨x,hx,y,hy,hz,ho⟩ := orient A hv hw hs
    refine mem_biUnion.mpr ⟨(x,y),mem_image.mpr ⟨(((x : ZMod n),(y : ZMod n)),x/n,y/n),?_,?_⟩,ho⟩
    · refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).2,
        (mem_filter.mp hy).2⟩,?_,primitive ho hc⟩,mem_product.mpr ⟨?_,?_⟩⟩
      · simpa using (mem_filter.mp hz).2
      · exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (bounds A hx).2)
      · exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (bounds A hy).2)
    · simp only [f,ZMod.val_natCast,Nat.mod_add_div]
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  have hk : #(U.image f) ≤ #(triples A) * (4 * 4) := by
    simpa only [U,card_product,card_range] using (card_image_le (s := U) (f := f))
  calc
    _ ≤ ∑ _ ∈ U.image f, 6 := sum_le_sum fun i _ => orient_size _ i
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; omega

end CoprimeThirds.Lift
