module

public import UniformCount.PlaneIteration
public import UniformCount.PoolBound
public import UniformCount.SiteFill

/-! Projection §3 with all endpoint costs in positions. Give every
position outside the pools its own label. A label costs at most t
positions. This also pays for any deletion by the configuration lemma. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Switch

variable {I P G V : Type} [DecidableEq P] [AddCommGroup G] [AddCommGroup V]
  {N t R m n q : ℕ} {S : Finset P}

theorem labels (W : Fin N → Finset P) (hd : Pairwise (Function.onFun Disjoint W))
    (ht : 1 ≤ t) (hc : ∀ j, (W j).card ≤ t) :
    ∃ u : P → Fin N ⊕ P, (∀ j p, u p = .inl j ↔ p ∈ W j) ∧
      ∀ D : Finset P, D.card ≤ (D.image u).card * t := by
  classical
  let u (p : P) : Fin N ⊕ P := if h : ∃ j, p ∈ W j then .inl h.choose else .inr p
  have hu (j p) : u p = .inl j ↔ p ∈ W j := by
    unfold u
    split
    next h =>
      simp only [Sum.inl.injEq]
      exact ⟨fun he => he ▸ h.choose_spec,fun hp => by_contra fun hn =>
        disjoint_left.mp (hd hn) h.choose_spec hp⟩
    next h => simp [show p ∉ W j from fun h' => h ⟨_,h'⟩]
  let f : Fin N ⊕ P → Finset P := Sum.elim W fun p => {p}
  refine ⟨u,hu,fun D => ?_⟩
  have sub : D ⊆ (D.image u).biUnion f := by
    intro p hp
    refine mem_biUnion.mpr ⟨_,mem_image_of_mem u hp,?_⟩
    unfold u
    split
    next h => exact h.choose_spec
    exact mem_singleton_self _
  apply (card_le_card sub).trans
  apply card_biUnion_le_card_mul
  rintro (j|p) _
  · exact hc j
  simpa [f] using ht

def needed (m R : ℕ) := m*(3*R)+R+3

variable [Fintype I] [DecidableEq I] [Nonempty I] {tag : P → I}
  {Λ : Type} [AddCommGroup Λ]

set_option maxHeartbeats 900000 in
theorem clean_span [Finite G] [Finite V] (hm : 1 ≤ m) (ht : 1 ≤ t) (hR : 2 ≤ R)
    (hn : ∀ v : V, n • v = 0) (a : P → G) {ι : ZMod q →+ G} (π : G →+ V)
    (he : π.ker = ι.range) (A : Finset (ZMod q)) (hA : A.card < m)
    (ha : ∀ T : Finset P, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A)
    (l : P → XY) (H : AddSubgroup V) (hH : spanMoves S (π ∘ a) l R ≤ H)
    (pools : Pools (π ∘ a) H S t (needed m R))
    (y : I → Λ) (f : Λ →+ V ⧸ H)
    (hf : ∀ p ∈ S, f (y (tag p)) = QuotientAddGroup.mk' H (π (a p)))
    (z : I → ℤ) (hz : f (eval y z) = 0)
    (hs : ∀ i, (needed m R*t : ℕ) < z i ∧ z i + ↑(needed m R*t) ≤ counts tag S i) :
    ∃ U ⊆ S, S.card ≤ U.card+needed m R*t ∧
      let K := spanMoves U a l R
      Nat.card K ≤ (m-1).factorial * Nat.card H ∧
      ∀ x ∈ K, π x = 0 → (m-1).factorial • x = 0 := by
  classical
  obtain ⟨W,hd,hw⟩ := pools
  obtain ⟨u,hu,hu'⟩ := labels W hd ht (fun j => (hw j).2.1)
  let J := Fin (needed m R) ⊕ P
  let T : Finset J := univ.image Sum.inl
  have ht' : m*(3*R)+R+3 ≤ T.card := by
    unfold T; rw [card_image_of_injective _ Sum.inl_injective,card_univ,Fintype.card_fin]; exact le_rfl
  choose B hb cov using fun j => (hw j).2.2
  let L : J → Finset P := Sum.elim B fun _ => ∅
  let Q (e : Switch P) := e.used ⊆ S ∧ (e.used.image u).card ≤ R ∧ π (delta a e) ∈ H
  have hc (e) (h : Q e) := h.2.1
  have cover : ∀ j ∈ T, ∀ v : H, ∃ e, Q e ∧ (∀ i ∈ e.used, u i = j) ∧
      π (delta a e) = v ∧ e.left = L j := by
    intro j hj v
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    obtain ⟨U,hU,he⟩ := cov i _ v.property
    let e : Switch P := ⟨B i,U⟩
    have sub : e.used ⊆ W i := union_subset (hb i) hU
    have val : π (delta a e) = v := by simpa [delta,e] using he
    have small : e.used.image u ⊆ {Sum.inl i} :=
      image_subset_iff.mpr fun _ h => mem_singleton.mpr ((hu i _).mpr (sub h))
    exact ⟨e,⟨sub.trans (hw i).1,(card_le_card small).trans (by simp; omega),val.symm ▸ v.property⟩,
      fun _ h => (hu i _).mpr (sub h),val,rfl⟩
  obtain ⟨D,hD,hK⟩ := pool_bound hm hn a π he A hA ha H u Q hc (fun _ h => h.2.2) T ht' L cover (by
    intro E hdis hE j hj hfresh
    obtain ⟨j,_,rfl⟩ := mem_image.mp hj
    let Y := univ.biUnion fun i => (E i).used
    let Z := Y ∪ W j
    let X := univ.biUnion fun i => (E i).left
    have hsub (e) (h : Config Q e) : e.used ⊆ S := by
      cases h with
      | pair h h' _ => rw [used_join]; exact union_subset h.1 h'.1
      | triple h h' h'' _ _ _ => rw [used_join,used_join]; exact union_subset (union_subset h.1 h'.1) h''.1
    have hy : Y ⊆ S := biUnion_subset.mpr fun i _ => hsub _ (hE i).1
    have hxy : X ⊆ Y := biUnion_mono fun _ _ => subset_union_left
    have dy : Disjoint Y (W j) := (disjoint_biUnion_left ..).mpr fun i _ =>
      disjoint_left.mpr fun p hp hp' => hfresh i (mem_image.mpr ⟨p,hp,(hu j p).mpr hp'⟩)
    have hsize : Z.card ≤ needed m R*t := by
      have h := card_biUnion_le_card_mul univ (fun i => (E i).used) (3*R*t)
        (fun i _ => (hu' _).trans (Nat.mul_le_mul_right _ (config_cost u Q hc _ (hE i).1)))
      rw [card_univ,Fintype.card_fin,← mul_assoc] at h
      apply (card_union_le ..).trans
      apply (Nat.add_le_add h (hw j).2.1).trans
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by unfold needed; omega)
    obtain ⟨F,hF,hne,hcnt⟩ := filler tag S Z (X ∪ B j) (union_subset_union hxy (hb j))
      (union_subset hy (hw j).1) z (fun i => by have := hs i; omega)
    have df : Disjoint F Z := disjoint_sdiff.symm.mono_left hF
    refine ⟨F,hne,fun i => df.mono_right ((subset_biUnion_of_mem (fun i => (E i).used)
      (mem_univ i)).trans subset_union_left),?_,?_⟩
    · rintro h
      obtain ⟨p,hp,hp'⟩ := mem_image.mp h
      exact disjoint_left.mp df hp (mem_union_right _ ((hu j p).mp hp'))
    have dx : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun i => (E i).left :=
      fun _ _ _ _ h => (hdis h).mono subset_union_left subset_union_left
    have all : F ∪ (X ∪ B j) ⊆ S :=
      union_subset (hF.trans sdiff_subset) (union_subset (hxy.trans hy) ((hb j).trans (hw j).1))
    rw [← hcnt,count_sum,map_sum,sum_congr rfl (fun p hp => hf p (all hp)),
      ← map_sum,← map_sum,sum_union (df.mono_right (union_subset_union hxy (hb j))),
      sum_union (dy.mono hxy (hb j)),← add_assoc] at hz
    unfold X at hz
    rw [sum_biUnion dx] at hz
    exact (QuotientAddGroup.eq_zero_iff _).mp hz)
  have loss := (hu' D).trans (Nat.mul_le_mul_right t (hD.trans
    (show m*(3*R) ≤ needed m R by unfold needed; omega)))
  refine ⟨S \ D,sdiff_subset,card_le_card_sdiff_add_card.trans (Nat.add_le_add_left loss _),?_⟩
  have h := hK (spanMoves (S \ D) a l R) (by
    apply AddSubgroup.closure_mono
    rintro _ ⟨e,he,rfl⟩
    have hh : Balanced S l R e := ⟨he.1.trans sdiff_subset,he.2⟩
    have hm : delta (π ∘ a) e ∈ H := hH (AddSubgroup.subset_closure ⟨_,hh,rfl⟩)
    refine ⟨e,⟨hh.1,card_image_le.trans he.2.1,by simpa [delta] using hm⟩,
      disjoint_sdiff.mono_right he.1,rfl⟩)
  exact ⟨h.1,fun x hx => (h.2 x hx).1⟩

end UniformCount.Columns
