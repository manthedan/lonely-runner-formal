module

public import UniformCount.PlaneLabels
import Mathlib.Algebra.Module.BigOperators

/-! Run the vector and lifted phases at a common scale. If there is
no forbidden coset with slack, stop immediately. Otherwise the forbidden
site itself supplies the filler needed by the vector phase. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Row

variable {I P G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [DecidableEq P] [AddCommGroup G] [Finite G]
  {R D n B d t J X m q : ℕ} [NeZero n] {y : I → XY} {tag : P → I} {S : Finset P}

def Admits (tag : P → I) (S : Finset P) (c : I → G) (ι : ZMod q →+ G)
    (A : Finset (ZMod q)) (w : ℕ) :=
  ∀ z : I → ℤ, (∀ i, (w:ℤ) < z i ∧ z i + w ≤ counts tag S i) →
    ∀ j, eval c z = ι j → j ∈ A

omit [Finite G] in
theorem admits_pool (a : P → G) (ι : ZMod q →+ G)
    (A : Finset (ZMod q)) (ha : ∀ T : Finset P, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A)
    (K : AddSubgroup G) (c : I → G ⧸ K)
    (hc : ∀ p ∈ S, c (tag p) = QuotientAddGroup.mk' K (a p))
    (W : Finset P) (hw : W ⊆ S) (ht : W.card ≤ t) (hp : Pool a K W) :
    Admits tag S c ((QuotientAddGroup.mk' K).comp ι) A t := by
  obtain ⟨L,hl,hp⟩ := hp
  intro z hz j hj
  obtain ⟨U,hu,hne,he⟩ := filler tag S W L hl hw z (fun i => by have := hz i; omega)
  have sub := union_subset (hu.trans sdiff_subset) (hl.trans hw)
  let f := QuotientAddGroup.mk' K
  have hd := disjoint_sdiff.symm.mono_left hu
  have hz' : ι j - ((∑ i ∈ U, a i) + ∑ i ∈ L, a i) ∈ K := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change f _ = 0
    rw [map_sub,sub_eq_zero,← sum_union (hd.mono_right hl),map_sum]
    rw [← he,count_sum] at hj
    exact hj.symm.trans (sum_congr rfl (fun p h => hc p (sub h)))
  obtain ⟨V,hv,h⟩ := hp _ hz'
  apply ha (U ∪ V) (hne.mono subset_union_left)
  rw [sum_union (hd.mono_right hv)]
  rw [← sub_sub] at h
  rw [add_comm]; exact eq_sub_iff_add_eq.mp (sub_left_inj.mp h)

def totalCost (J b B N t : ℕ) := 2*allowance J b B N t + N*t

namespace Frame

variable (f : Frame y R d)
include f

omit [Nonempty I] [Finite G] in
theorem data (a : P → G) (hs : ∀ i, R ≤ (S.filter fun p => tag p = i).card) :
    let K := spanMoves S a (y ∘ tag) R
    ∃ c : I → G ⧸ K, (∀ p ∈ S, c (tag p) = QuotientAddGroup.mk' K (a p)) ∧
      ∀ z, eval y z = 0 → eval c z = 0 := by
  obtain ⟨g,hg⟩ := f.stage a hs
  refine ⟨g ∘ f.l,hg,fun z hz => ?_⟩
  have h : eval f.l z = 0 := by
    apply (eval y).range.subtype_injective
    rw [eval_map,map_zero,show (eval y).range.subtype ∘ f.l = y from funext f.val,hz]
  rw [← eval_map,h,map_zero]

set_option maxHeartbeats 900000 in
theorem phases (hm : 1 ≤ m) (ht : 1 ≤ t)
    (F : Cube n →+ ZMod n × ZMod n) (hf : Nat.card F.ker ≤ B*n)
    (a : P → G) {ι : ZMod q →+ G} (π : G →+ Cube n) (he : π.ker = ι.range)
    (A : Finset (ZMod q)) (hA : A.card < m)
    (ha : ∀ T : Finset P, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A)
    (hv : ∀ p ∈ S, F (π (a p)) = reduceXY n (y (tag p)))
    (hb : Budget n t (m-1).factorial B J R ((X+1)*charge (Fintype.card I) R) D)
    (hx : S.card ≤ X*n)
    (hrest : ∀ U ⊆ S, S.card ≤ U.card+totalCost J (m-1).factorial B (needed m R) t →
      (∀ i, R ≤ (U.filter fun p => tag p = i).card) ∧
      n^3 < J * Nat.card (AddSubgroup.closure (↑(U.image (π ∘ a)) : Set (Cube n)))) :
    ∃ U ⊆ S, S.card ≤ U.card+totalCost J (m-1).factorial B (needed m R) t ∧
      (Third F (π ∘ a) U (height B D R d) ∨
        ∃ K : AddSubgroup G, K.map π ≤ F.ker ∧ ∃ c : I → G ⧸ K,
          (∀ p ∈ U, c (tag p) = QuotientAddGroup.mk' K (a p)) ∧
          (∀ z, eval y z = 0 → eval c z = 0) ∧
          Admits tag U c ((QuotientAddGroup.mk' K).comp ι) A (needed m R*t)) := by
  let b := (m-1).factorial
  let N := needed m R
  let C := allowance J b B N t
  let v := π ∘ a
  let H (U) := spanMoves U v (y ∘ tag) R
  let K (U) := spanMoves U a (y ∘ tag) R
  have sub (U) (hu : U ⊆ S) : H U ≤ F.ker :=
    span_le U v (y ∘ tag) R F (reduceXY n) (fun _ h => hv _ (hu h))
  have sub' (U) (hu : U ⊆ S) : (K U).map π ≤ F.ker := by
    unfold K; rw [span_map]; exact sub U hu
  have size (U) (hu : U ⊆ S) : Nat.card (H U) ≤ B*n :=
    (AddSubgroup.card_le_of_le (sub U hu)).trans hf
  change ∀ U ⊆ S, S.card ≤ U.card+ (2*C+N*t) → _ at hrest
  have big (U) (hu : U ⊆ S) (hl : S.card ≤ U.card+(2*C+N*t)) : n < J * Nat.card (H U) := by
    obtain ⟨hs,hd⟩ := hrest U hu hl
    obtain ⟨g,hg⟩ := f.stage v hs
    exact plane_volume U v y (H U) g (fun _ h => ⟨_,hg _ h⟩) hd
  have cap : Nat.card (H S) ≤ b*B*n := by
    rw [mul_assoc]; exact (size S Subset.rfl).trans (Nat.le_mul_of_pos_left _ hb.pos)
  obtain ⟨U,hu,hl,hout⟩ := f.iterate (N := N) F hf v (AddMonoidHom.id _) hv cap
    (fun x _ hx => by change x = 0 at hx; rw [hx,smul_zero]) hb hx
    (fun U hu h => by
      change S.card ≤ U.card+C at h
      exact ⟨(hrest U hu (by omega)).1,big U hu (by omega)⟩)
  change S.card ≤ U.card+C at hl
  have loss : S.card ≤ U.card+totalCost J b B N t := by change S.card ≤ U.card+(2*C+N*t); omega
  rcases hout with hp | h
  · obtain ⟨c,hc,rel⟩ := f.data a (hrest U hu loss).1
    by_cases had : Admits tag U c ((QuotientAddGroup.mk' (K U)).comp ι) A (N*t)
    · exact ⟨U,hu,loss,Or.inr ⟨K U,sub' U hu,c,hc,rel,had⟩⟩
    unfold Admits at had
    push Not at had
    obtain ⟨z,hz,j,hj,_⟩ := had
    let r := (QuotientAddGroup.mk' (H U)).comp π
    have hk : K U ≤ r.ker := fun x h =>
      (QuotientAddGroup.eq_zero_iff _).mpr (show π x ∈ H U by
        unfold H v; rw [← span_map]; exact ⟨_,h,rfl⟩)
    let g := QuotientAddGroup.lift (K U) r hk
    have hg (x : G) : g (QuotientAddGroup.mk' (K U) x) = r x := rfl
    have hz' : AddMonoidHom.id _ (eval (g ∘ c) z) = 0 := by
      change eval (g ∘ c) z = 0
      rw [← eval_map,hj,AddMonoidHom.comp_apply,hg,AddMonoidHom.comp_apply,
        AddMonoidHom.mem_ker.mp (show ι j ∈ π.ker by rw [he]; exact ⟨_,rfl⟩),map_zero]
    obtain ⟨T,hT,hTsize,hcap,htor⟩ := clean_span hm ht f.size kills a π he A hA ha
      (y ∘ tag) (H U) le_rfl hp (g ∘ c) (AddMonoidHom.id _) (fun i hi => by
        simp only [Function.comp_apply,hc i hi]; rfl) z hz' hz
    have hts := hT.trans hu
    change U.card ≤ T.card+N*t at hTsize
    have cap' : Nat.card (K T) ≤ b*B*n := by
      rw [mul_assoc]; exact hcap.trans (Nat.mul_le_mul_left _ (size U hu))
    obtain ⟨V,hv',hl',hout⟩ := f.iterate (N := N) F hf a π (fun _ h => hv _ (hts h))
      cap' htor hb ((card_le_card hts).trans hx) (fun V hV h => by
        change T.card ≤ V.card+C at h
        have hvs := hV.trans hts
        refine ⟨(hrest V hvs (by omega)).1, (big V hvs (by omega)).trans_le (Nat.mul_le_mul_left _ ?_)⟩
        unfold H v
        rw [← span_map]
        let h := π.comp (K V).subtype
        have eq : (K V).map π = h.range := by rw [AddMonoidHom.range_comp,AddSubgroup.range_subtype]
        rw [eq]; exact Nat.card_le_card_of_surjective _ h.rangeRestrict_surjective)
    change T.card ≤ V.card+C at hl'
    have hvs := hv'.trans hts
    have loss' : S.card ≤ V.card+(2*C+N*t) := by omega
    refine ⟨V,hvs,loss',?_⟩
    rcases hout with ⟨W,_,hw⟩ | h
    · obtain ⟨c',hc',rel'⟩ := f.data a (hrest V hvs loss').1
      have hN : 1 ≤ N := by unfold N needed; omega
      obtain ⟨hs,hw,hp⟩ := hw ⟨0,hN⟩
      exact Or.inr ⟨K V,sub' V hvs,c',hc',rel',admits_pool a ι A ha _ c' hc' _ hs
        (hw.trans (Nat.le_mul_of_pos_left _ hN)) hp⟩
    exact Or.inl h
  exact ⟨U,hu,loss,Or.inl h⟩

end Frame
end UniformCount.Columns
