module

public import CoprimeThirds.UniformInterface
public import CoprimeThirds.PrimitiveRemoval

/-! # From directed edge deletions to removal of primitive triples

A label is discarded when at least a third of its translates were
discarded. If three surviving labels add correctly, some common translate
of the triangle avoids all three bad sets at once.
-/

@[expose] public section
namespace CoprimeThirds.Removal
open Finset

variable {m d : ℕ} [NeZero m] {Y : Finset ℕ}

private def label (e : ZMod m × ZMod m) : ℕ := (e.2 - e.1).val

/-- One deletion set works simultaneously in all three positions. -/
private theorem delete_labels (hY : PositiveSymmetric m Y)
    (B : Finset (ZMod m × ZMod m)) :
    ∃ D : Finset ℕ, #D * m ≤ 3 * #B ∧
    ∀ v ∈ Y \ D, ∀ w ∈ Y \ D, (v+w) % m ∈ Y \ D →
      ∃ a : ZMod m, (a,a+v) ∉ B ∧ (a+v,a+v+w) ∉ B ∧ (a,a+v+w) ∉ B := by
  let F (v : ℕ) := B.filter fun e => label e = v
  let D := Y.filter fun v => m ≤ 3 * #(F v)
  refine ⟨D,?_,?_⟩
  · have ht : ∑ v ∈ D, #(F v) ≤ #B := by
      unfold F
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le ..
    calc
      #D * m = ∑ _ ∈ D, m := by simp
      _ ≤ ∑ v ∈ D, 3 * #(F v) := sum_le_sum fun _ hv => (mem_filter.mp hv).2
      _ ≤ 3 * #B := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ ht
  let T (v : ℕ) := (F v).image Prod.fst
  have small (v : ℕ) (hv : v ∈ Y \ D) : 3 * #(T v) < m := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ card_image_le)
    exact lt_of_not_ge fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h⟩)
  have start (a : ZMod m) (v : ℕ) (hv : v ∈ Y \ D) (h : (a,a+v) ∈ B) : a ∈ T v := by
    refine mem_image.mpr ⟨_, mem_filter.mpr ⟨h,?_⟩, rfl⟩
    change ((a+v)-a).val = v
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (hY _ (mem_sdiff.mp hv).1).2.1]
  intro v hv w hw hz
  let U := (T w).image (fun a => a - (v : ZMod m))
  have hu : #U ≤ #(T w) := card_image_le
  let V := T v ∪ U ∪ T ((v+w)%m)
  have hv' : #V < #(univ : Finset (ZMod m)) := by
    rw [card_univ, ZMod.card]
    apply lt_of_le_of_lt (card_union_le ..)
    have h := card_union_le (T v) U
    have ha := small v hv
    have hb := small w hw
    have hc := small _ hz
    omega
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hv'
  simp only [V,mem_union,not_or] at ha
  refine ⟨a,fun h => ha.1.1 (start a v hv h),?_,?_⟩
  · intro h
    exact ha.1.2 (mem_image.mpr ⟨_,start (a+v) w hw h,add_sub_cancel_right ..⟩)
  · intro h
    apply ha.2
    apply start _ _ hz
    rwa [ZMod.natCast_mod, Nat.cast_add, ← add_assoc]

/-- The usual undirected Cayley graph, with zero excluded by symmetry. -/
private def cayley (hY : PositiveSymmetric m Y) : SimpleGraph (ZMod m) where
  Adj a b := (b-a).val ∈ Y
  symm := by
    constructor
    intro a b h
    obtain ⟨hp,_,hr⟩ := hY _ h
    have : NeZero (b-a) := ⟨ZMod.val_pos.mp hp⟩
    change (a-b).val ∈ Y
    rwa [← neg_sub b a, ZMod.val_neg_of_ne_zero]
  loopless := by
    constructor
    intro a h
    have hp := (hY _ h).1
    simp at hp

private theorem common_iff {p : ℕ} (hp : p ∣ m) (a b : ZMod m) :
    a.val % p = b.val % p ↔ p ∣ (b-a).val := by
  change a.val ≡ b.val [MOD p] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_val,
    ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_sub hp, sub_eq_zero, eq_comm]

private theorem primitive_coprime (hd : d ∣ m) {a b c : ZMod m} (h : Primitive d a b c) :
    Nat.Coprime (Nat.gcd (b-a).val (c-b).val) d := by
  by_contra hc
  obtain ⟨p,hp,hp',hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  obtain ⟨hv,hw⟩ := Nat.dvd_gcd_iff.mp hp'
  exact h p (hp.mem_primeFactors hpd (Nat.pos_of_dvd_of_pos hd (NeZero.pos m)).ne')
    ⟨(common_iff (hpd.trans hd) a b).mpr hv,(common_iff (hpd.trans hd) b c).mpr hw⟩

/-- Each primitive triangle is specified by a tested pair and a starting
point. The graph counts ordered triples. -/
private theorem primitive_bound (hd : d ∣ m) (hY : PositiveSymmetric m Y) :
    #(primTriangles d (cayley hY)) ≤ m * #(testedPairs m d Y) := by
  classical
  let f : ZMod m × ZMod m × ZMod m → ZMod m × ℕ × ℕ :=
    fun (a,b,c) => (a,(b-a).val,(c-b).val)
  have hf : Function.Injective f := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
    simp only [f,Prod.mk.injEq] at h
    obtain ⟨rfl,h₁,h₂⟩ := h
    obtain rfl := sub_left_inj.mp (ZMod.val_injective m h₁)
    obtain rfl := sub_left_inj.mp (ZMod.val_injective m h₂)
    rfl
  refine le_trans (b := #((univ : Finset (ZMod m)) ×ˢ testedPairs m d Y)) ?_
    (by rw [card_product, card_univ, ZMod.card])
  apply card_le_card_of_injOn f _ hf.injOn
  rintro ⟨a,b,c⟩ h
  obtain ⟨_,hab,hac,hbc,hp⟩ := mem_filter.mp h
  refine mem_product.mpr ⟨mem_univ _,mem_testedPairs.mpr
    ⟨⟨hab,hbc⟩,?_,primitive_coprime hd hp⟩⟩
  rw [← ZMod.val_add, show b-a+(c-b) = c-a by abel]
  exact hac

/-- Uniform removal for three copies of a symmetric subset of a cyclic
group, deduced from the prime-sensitive graph removal theorem. -/
theorem transfer : GraphRemoval → UniformRemoval := by
  intro hr ε hε
  obtain ⟨B,η,hη,hG⟩ := hr (ε/3) (by positivity)
  refine ⟨B,η,hη,?_⟩
  intro m d hm hd Y hY ht
  let : NeZero m := ⟨hm.ne'⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have htri : (#(primTriangles d (cayley hY)) : ℝ) < η * (m : ℝ)^3 := by
    refine lt_of_le_of_lt (Nat.cast_le.mpr (primitive_bound hd hY)) ?_
    rw [Nat.cast_mul]
    linarith only [mul_lt_mul_of_pos_left ht hm']
  obtain ⟨E,hE,hbad⟩ := hG m d hd (cayley hY) htri
  obtain ⟨D,hD,hgood⟩ := delete_labels hY E
  refine ⟨fun _ => D,?_,?_⟩
  · intro _
    apply le_of_mul_le_mul_right _ hm'
    have hc : (#D : ℝ) * m ≤ 3 * #E := by exact_mod_cast hD
    linarith
  intro v hv w hw hz
  obtain ⟨a,hv',hw',hz'⟩ := hgood v hv w hw hz
  have he (a : ZMod m) (u : ℕ) (hu : u ∈ Y \ D) : (a+u-a).val = u := by
    rw [add_sub_cancel_left,ZMod.val_natCast_of_lt (hY _ (mem_sdiff.mp hu).1).2.1]
  have hab : (cayley hY).Adj a (a+v) := by
    change (a+v-a).val ∈ Y
    rw [he _ _ hv]
    exact (mem_sdiff.mp hv).1
  have hbc : (cayley hY).Adj (a+v) (a+v+w) := by
    change (a+v+w-(a+v)).val ∈ Y
    rw [he _ _ hw]
    exact (mem_sdiff.mp hw).1
  have hac : (cayley hY).Adj a (a+v+w) := by
    change (a+v+w-a).val ∈ Y
    rw [add_assoc, ← Nat.cast_add, ← ZMod.natCast_mod, he _ _ hz]
    exact (mem_sdiff.mp hz).1
  by_contra hn
  have hav : Avoid B d a (a+v) (a+v+w) := by
    intro p hp hpb hj
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    rw [Joint, common_iff (hpd.trans hd), common_iff (hpd.trans hd),
      he _ _ hv, he _ _ hw] at hj
    exact hn ⟨p,hpp,hpb,hpd,hj⟩
  exact (hbad _ _ _ hab hac hbc hav).elim hv' fun h => h.elim hz' hw'

end CoprimeThirds.Removal
