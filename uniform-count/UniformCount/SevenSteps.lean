module

public import UniformCount.RayRectangle
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Count nonzero parities using primitive ray representatives.
If every diagonal is primitive the list has at most seven columns. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

abbrev Color := ParityVector 3

variable {g : (I → ℤ) → Color} {z : I → I → ℤ} {f : I → ℝ}

structure Steps (y : I → XYZ) (g : (I → ℤ) → Color) (z : I → I → ℤ) (f : I → ℝ) : Prop where
  hv : Vertex y
  hn : ∀ i, y i ≠ 0
  inj : Function.Injective y
  hg : ExactParity y g
  hs : ∀ l, FirstStep y l (z l) (f l)
  diag : ∀ i j k r, Diagonal y i j k r → f k = 1

omit [Fintype I] in
theorem Flat.eq {S T : Finset I} (h : Flat y S) (h' : Flat y T)
    (hi : i ∈ S) (hj : j ∈ S) (hi' : i ∈ T) (hj' : j ∈ T) (hne : i ≠ j) : S = T := by
  ext k
  rw [← or_iff_left hne (a := k ∈ S),← h i hi j hj, h' i hi' j hj',or_iff_left hne]

def Spare (y : I → XYZ) (g : (I → ℤ) → Color) (z : I → I → ℤ) (p q : Color) :=
  q ≠ 0 ∧ (∀ l, g (z l) ≠ q) ∧ ∃ S, Flat y S ∧
    (∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ g (z i) = p ∧ g (z j) = p) ∧
    ∃ a, Inside y S a ∧ g a = q

namespace Steps
variable (H : Steps y g z f) {S T : Finset I}
include H

theorem apart : Apart y := H.hv.apart H.hn H.inj

theorem size (h : Flat y S) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    S.card ≤ 3 :=
  H.hv.plane_set H.apart H.hn hne S fun k hk => (h i hi j hj k).mpr (.inl hk)

theorem confined (h : Flat y S) {a b t} (ha : Inside y S a) (he : g a = g b)
    (ht : HullPoint y b t) (hk : 0 < t k) : k ∈ S := by
  obtain ⟨i,hi,j,hj,hne,hm⟩ := ha
  exact ((h i hi j hj k).mp (hm.confined H.hv H.apart H.hg hne he ht hk)).resolve_right hne

theorem same_plane (h : Flat y S) (h' : Flat y T) {a b}
    (ha : Inside y S a) (hb : Inside y T b) (he : g a = g b) : S = T := by
  obtain ⟨i,hi,j,hj,hne,t,ht,h1,h2⟩ := hb
  exact h.eq h' (H.confined h ha he ht h1) (H.confined h ha he ht h2) hi hj hne

theorem unique {p r q} (hp : Spare y g z p q) (hr : Spare y g z r q) : p = r := by
  classical
  obtain ⟨_,_,S,hs,⟨i,hi,j,hj,hij,ei,ej⟩,a,ha,ea⟩ := hp
  obtain ⟨_,_,T,ht,⟨k,hk,l,hl,hkl,ek,el⟩,b,hb,eb⟩ := hr
  have := H.same_plane hs ht ha hb (ea.trans eb.symm)
  subst T
  by_contra hn
  have diff (u v) (hu : g (z u) = p) (hv : g (z v) = r) : u ≠ v := fun e =>
    hn (hu.symm.trans ((congrArg (g ∘ z) e).trans hv))
  have sub : ({i,j,k,l} : Finset I) ⊆ S := by simp [insert_subset_iff,hi,hj,hk,hl]
  have lt := (card_le_card sub).trans (H.size hs hi hj hij)
  simp [hij,hkl,diff i k ei ek,diff i l ei el,diff j k ej ek,diff j l ej el] at lt

theorem three (R : Finset I) (eq : ∀ i ∈ R, ∀ j ∈ R, g (z i) = g (z j)) : R.card ≤ 3 := by
  classical
  by_contra! hl
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < R.card)
  obtain ⟨k,hk,hd⟩ : ∃ k ∈ R, triple (y i) (y j) (y k) ≠ 0 := by
    by_contra! hf
    exact hl.not_ge (H.hv.plane_set H.apart H.hn hij R hf)
  have hlt : ({i,j,k} : Finset I).card < R.card := by
    have := card_insert_le i {j,k}
    have := card_insert_le j {k}
    rw [card_singleton] at this
    omega
  obtain ⟨d,hd',hne⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert,mem_singleton,not_or] at hne
  obtain ⟨p,hp,r,hr,hn',he⟩ := frame_pair R hi hj hk hd' hd
    (H.apart i d (Ne.symm hne.1)) (H.apart j d (Ne.symm hne.2.1)) (H.apart k d (Ne.symm hne.2.2))
  exact H.hv.no_pair H.apart H.hg.1 (fun i => (H.hs i).ray) (fun e => hn' (congrArg y e))
    (eq _ hp _ hr) he

theorem space (h : Flat y S) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    {p} (ei : g (z i) = p) (ej : g (z j) = p)
    (B : Finset Color) (mem : ∀ q, q ≠ 0 → Spectrum y g z S q → q ∈ B) :
    S.card ≤ B.card := by
  classical
  have cap := H.size h hi hj hne
  by_cases eq : S.card = 3
  · obtain ⟨u,hu,v,hv,w,hw,r,hd⟩ := H.hv.triangle H.inj H.hn eq
      (fun a ha b hb c hc => (h a ha b hb c).mpr (.inl hc))
    rw [eq]
    exact rectangle_three hd hu hv hw H.apart H.hg H.hs (H.diag _ _ _ _ hd) B mem
  obtain ⟨a,ha,h0,hn⟩ := H.hg.1.between (H.apart i j hne) (H.hs i).ray (H.hs j).ray (ei.trans ej.symm)
  have mi := mem _ ((H.hs i).odd H.hg) (.inl ⟨i,hi,rfl⟩)
  have ma := mem _ h0 (.inr ⟨a,⟨i,hi,j,hj,hne,ha.counts⟩,rfl⟩)
  exact (show S.card ≤ 2 by omega).trans (one_lt_card.mpr ⟨_,ma,_,mi,hn⟩)

theorem charge (p : Color) (R : Finset I) (hr : ∀ i ∈ R, g (z i) = p)
    (U : Finset Color) (hu : ∀ q, Spare y g z p q → q ∈ U) : R.card ≤ 1 + U.card := by
  classical
  by_contra! lo
  have cap := H.three R fun i hi j hj => (hr i hi).trans (hr j hj).symm
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < R.card)
  have get (j) (hj : j ∈ R) (hne : i ≠ j) :
      ∃ S, Flat y S ∧ i ∈ S ∧ j ∈ S ∧ ∃ a, Inside y S a ∧ g a ∈ U := by
    obtain ⟨S,hi',hj',hs⟩ := plane_flat H.apart hne
    let V := U.filter fun q => ∃ a, Inside y S a ∧ g a = q
    let B := S.image (g ∘ z) ∪ V
    have mem (q) (hq : q ≠ 0) (h : Spectrum y g z S q) : q ∈ B := by
      rcases h with ⟨l,hl,he⟩|⟨a,ha,he⟩
      · exact mem_union_left _ (mem_image.mpr ⟨_,hl,he⟩)
      by_cases ho : ∀ l, g (z l) ≠ q
      · exact mem_union_right _ (mem_filter.mpr ⟨hu _ ⟨hq,ho,S,hs,
          ⟨i,hi',j,hj',hne,hr _ hi,hr _ hj⟩,a,ha,he⟩,a,ha,he⟩)
      push Not at ho
      obtain ⟨l,hl⟩ := ho
      obtain ⟨t,ht,hp⟩ := (H.hs l).ray.counts
      exact mem_union_left _ (mem_image.mpr ⟨_,H.confined hs ha (he.trans hl.symm) ht hp,hl⟩)
    have gap := (H.space hs hi' hj' hne (hr _ hi) (hr _ hj) B mem).trans
      (card_union_le (S.image (g ∘ z)) V)
    have hlt : (S.image (g ∘ z)).card < S.card := lt_of_le_of_ne card_image_le (by
      intro hh; replace hh := card_image_iff.mp hh; exact hne (hh hi' hj' ((hr i hi).trans (hr j hj).symm)))
    obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < V.card)
    obtain ⟨hm,a,ha,rfl⟩ := mem_filter.mp hq
    exact ⟨_,hs,hi',hj',a,ha,hm⟩
  obtain ⟨S,hs,hi',hj',a,ha,hma⟩ := get j hj hij
  have pos := card_pos.mpr (show U.Nonempty from ⟨_,hma⟩)
  have one := card_le_one.mp (by omega : U.card ≤ 1)
  have sub : R ⊆ S := by
    intro l hl
    by_cases e : i = l
    · rwa [← e]
    obtain ⟨T,ht,_,hl',b,hb,hmb⟩ := get l hl e
    rwa [H.same_plane hs ht ha hb (one _ hma _ hmb)]
  have size := H.size hs hi' hj' hij
  have he := eq_of_subset_of_card_le sub (by omega)
  subst S
  have hh := H.space hs hi' hj' hij (hr _ hi) (hr _ hj) (R.image (g ∘ z) ∪ U) (by
    intro q hq h
    rcases h with ⟨l,hl,he⟩|⟨b,hb,he⟩
    · exact mem_union_left _ (mem_image.mpr ⟨_,hl,he⟩)
    by_cases ho : ∀ l, g (z l) ≠ q
    · exact mem_union_right _ (hu _ ⟨hq,ho,R,hs,⟨i,hi,j,hj,hij,hr i hi,hr j hj⟩,b,hb,he⟩)
    push Not at ho
    obtain ⟨l,hl⟩ := ho
    obtain ⟨t,ht,hp⟩ := (H.hs l).ray.counts
    exact mem_union_left _ (mem_image.mpr ⟨_,H.confined hs hb (he.trans hl.symm) ht hp,hl⟩))
  have := card_union_le (R.image (g ∘ z)) U
  have le : (R.image (g ∘ z)).card ≤ 1 := card_le_one.mpr (by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (hr _ hu).trans (hr _ hv).symm)
  omega

theorem count : Fintype.card I ≤ 7 := by
  classical
  let C := univ.image (g ∘ z)
  let R p := univ.filter fun i => g (z i) = p
  let T p := univ.filter (Spare y g z p)
  have sum := sum_le_sum (s := C) fun p _ => H.charge p (R p)
    (fun _ hi => (mem_filter.mp hi).2) (T p) (fun _ he => mem_filter.mpr ⟨mem_univ _,he⟩)
  have eq : ∑ p ∈ C, (R p).card = Fintype.card I := by
    simp only [R,card_eq_sum_ones]
    rw [sum_fiberwise_of_maps_to (t := C) (g := fun i => g (z i)) (fun i hi =>
      mem_image_of_mem (g ∘ z) hi : ∀ i ∈ univ, g (z i) ∈ C)]
    simp
  have ht : (C.biUnion T).card = ∑ p ∈ C, (T p).card := card_biUnion (by
    intro p _ q _ hn
    exact disjoint_left.mpr fun _ hp hq => hn (H.unique (mem_filter.mp hp).2 (mem_filter.mp hq).2))
  have hd : Disjoint C (C.biUnion T) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hx'
    obtain ⟨_,hn,_⟩ := (mem_filter.mp hp).2
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hn i rfl
  rw [eq,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,← ht,← card_union_of_disjoint hd] at sum
  have sub : C ∪ C.biUnion T ⊆ (univ : Finset Color).erase 0 := by
    intro x hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rcases mem_union.mp hx with hm|hm
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hm
      exact (H.hs i).odd H.hg
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hm
    exact (mem_filter.mp hp).2.1
  simpa [Color,ParityVector,ZMod.card] using sum.trans (card_le_card sub)

end Steps

theorem Vertex.short_diagonal (hv : Vertex y) (hi : Function.Injective y) (hn : ∀ i, y i ≠ 0)
    (hc : 7 < Fintype.card I) :
    ∃ i j k r a s, Diagonal y i j k r ∧ FirstStep y k a s ∧ 2*s ≤ 1 := by
  classical
  obtain ⟨g,h0,hh,hg⟩ := colors y
  choose z f hs using fun i => first_step (hn i)
  by_contra! he
  apply hc.not_ge
  exact Steps.count (y := y) (g := g) (z := z) (f := f)
    ⟨hv,hn,hi,⟨⟨h0,hh⟩,hg⟩,hs,fun i j k r h =>
      (hs k).unit.2.1.resolve_right (he _ _ _ _ _ _ h (hs k)).not_ge⟩

end UniformCount.Columns
