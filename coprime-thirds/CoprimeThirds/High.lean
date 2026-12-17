module

public import CoprimeThirds.NearKneserDefs
public import CoprimeThirds.NineEquality
public import CoprimeThirds.EndpointUpper

/-! Rounding to high-density lifts preserves freeness. An occupied
relation between three high lifts would survive the three deletions. -/

@[expose] public section
namespace CoprimeThirds.Rank.Nine
open Finset
open scoped Pointwise

variable {n m : ℕ} [NeZero n] [NeZero m] {A : Finset (ZMod n)} {ε : ℝ}

lemma high_inside (hd : 3*m ∣ n) (hm : m ∣ n) (he : ε ≤ 1/1000)
    {i : ZMod (3*m)} (hi : i ∈ high A hd)
    {s : ZMod m} (hs : ZMod.castHom (dvd_mul_left m 3) (ZMod m) i = s)
    {X : Finset (ZMod n)} (hx : X ⊆ fiber A hm s)
    (hdel : (#(fiber A hm s) : ℝ) ≤ #X + ε * (↑(n/m : ℕ) : ℝ)) :
    n/(3*m) < 2 * #(fiber X hd i) := by
  have hsub : fiber A hd i ⊆ fiber A hm s := by
    intro z hz
    refine mem_filter.mpr ⟨(mem_filter.mp hz).1,?_⟩
    rw [← hs,← (mem_filter.mp hz).2,← RingHom.comp_apply,ZMod.castHom_comp]
  have hcard := card_le_card (union_subset hsub hx)
  have hc := card_union_add_card_inter (fiber A hd i) X
  have hinter : fiber A hd i ∩ X = fiber X hd i := by
    ext x
    simp only [fiber,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(mem_filter.mp (hx h.1)).1,h.2⟩,h.1⟩⟩
  rw [hinter] at hc
  have hu : (#(fiber A hd i) : ℝ) + #X ≤ #(fiber A hm s) + (#(fiber X hd i) : ℝ) := by
    exact_mod_cast (show #(fiber A hd i) + #X ≤ #(fiber A hm s) + #(fiber X hd i) by omega)
  have hi' := (le_div_iff₀ (divisor_pos hd)).mp (mem_filter.mp hi).2
  have hn : n/m = 3*(n/(3*m)) := by
    rw [mul_comm 3 m,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel']
    exact (Nat.dvd_div_iff_mul_dvd hm).mpr (by rwa [mul_comm])
  rw [hn,Nat.cast_mul,Nat.cast_ofNat] at hdel
  have hp := divisor_pos hd
  exact_mod_cast (show (↑(n/(3*m) : ℕ) : ℝ) < 2 * (#(fiber X hd i) : ℝ) by
    linarith only [hu,hi',hdel,hp,mul_le_mul_of_nonneg_right he hp.le])

lemma high_free (hd : 3*m ∣ n) (hm : m ∣ n) (he : ε ≤ 1/1000)
    (ht : Trimmed A hm ε) : Free (high A hd) := by
  intro i hi j hj hk hc
  let f := ZMod.castHom (dvd_mul_left m 3) (ZMod m)
  have hp : Nat.Coprime ((f i).val.gcd (f j).val) m := by
    by_contra h
    obtain ⟨p,hp,hg,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    simp only [f,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast,Nat.dvd_gcd_iff,
      Nat.dvd_mod_iff hpm] at hg
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_gcd hg.1 hg.2)
      (hpm.trans (dvd_mul_left m 3)) hc
  obtain ⟨X,hx,Y,hy,Z,hz,hdis,hX,hY,hZ⟩ := ht _ _ hp
  have hi' := high_inside hd hm he hi rfl hx hX
  have hj' := high_inside hd hm he hj rfl hy hY
  have hk' := high_inside hd hm he hk (map_add f i j) hz hZ
  have := Nat.zero_le (n/(3*m))
  obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < #(fiber X hd i) by omega)
  let D := (fiber Y hd j).image (x+·)
  have hD : #D = #(fiber Y hd j) := card_image_of_injective _ (add_right_injective x)
  have hsep : Disjoint D (fiber Z hd (i+j)) := by
    apply disjoint_left.mpr
    intro z hz' hh
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hz'
    exact disjoint_left.mp hdis
      (mem_add.mpr ⟨_,(mem_filter.mp hx').1,_,(mem_filter.mp hy').1,rfl⟩) (mem_filter.mp hh).1
  have hu : #(D ∪ fiber Z hd (i+j)) ≤ n/(3*m) := by
    rw [← card_cast_fiber hd (i+j)]
    apply card_le_card
    intro z hh
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hh with h|h
    · obtain ⟨y,hy',rfl⟩ := mem_image.mp h
      rw [map_add,(mem_filter.mp hx').2,(mem_filter.mp hy').2]
    exact (mem_filter.mp h).2
  rw [card_union_of_disjoint hsep,hD] at hu
  omega

omit [NeZero n] in
lemma sorted_six (ho : Odd n) (h5 : ¬5 ∣ n) (p : ℕ) (hp : p ∈ n.primeFactors.erase 3) :
    Sorted p 6 := by
  obtain ⟨hne,hmem⟩ := mem_erase.mp hp
  obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hmem
  have hpo := ho.of_dvd_nat hpn
  have h7 : 7 ≤ p := by
    have := hpr.two_le
    have : p ≠ 5 := by rintro rfl; contradiction
    rw [Nat.odd_iff] at hpo
    omega
  exact sorted_of_endpoint h7 hpo (by norm_num)
    (by exact_mod_cast (show 6 ≤ p by omega)) (endpoint_all h7)

lemma high_shape (ho : Odd n) (h5 : ¬5 ∣ n) (hd : 3*m ∣ n) (hm : m ∣ n) (h3 : 3 ∣ m)
    (he : ε ≤ 1/1000) (ht : Trimmed A hm ε)
    (hh : ∀ i : ZMod m, #(fiber (high A hd) (dvd_mul_left m 3) i) =
      if 3 ∣ i.val then 2 else 1) :
    ∃ u : ZMod 9, ¬3 ∣ u.val ∧ high A hd = nineSet (3*m) u := by
  have ho' := ho.of_dvd_nat hd
  have h5' : ¬5 ∣ 3*m := fun h => h5 (h.trans hd)
  have h9 : 9 ∣ 3*m := by omega
  have h2 : ¬2 ∣ 3*m := by rw [Nat.odd_iff] at ho'; omega
  have h15 : ¬15 ∣ 3*m := by omega
  have hbound : #(high A hd) = bound (3*m) := by
    rw [bound,ite_eq_right h2,ite_eq_right h15,ite_eq_left h9]
    have hh' (i : ZMod m) : #(fiber (high A hd) (dvd_mul_left m 3) i) =
        1 + (if 3 ∣ i.val then 1 else 0) := by rw [hh]; split <;> decide
    have hu := sum_congr (s₁ := univ) rfl (fun i _ => hh' i)
    unfold fiber at hu
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ _ => mem_univ _),
      sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,ZMod.card] at hu
    have ht : #(univ.filter fun i : ZMod m => 3 ∣ i.val) = m/3 := mult_card h3
    rw [ht,smul_eq_mul,smul_eq_mul] at hu
    omega
  have hl := nine_equality ho' h9 h5' (sorted_six ho' h5') (high_free hd hm he ht) hbound
  rwa [Listed,ite_eq_right h2,ite_eq_right h15,ite_eq_left h9] at hl

end CoprimeThirds.Rank.Nine
