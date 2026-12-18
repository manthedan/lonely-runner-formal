module

public import UniformCount.PlanePool

/-! A single test in dimension two, valid in both phases. A test
either covers the specified group, spends a descent credit, or adds a
third row. The starting group may include moves on earlier pools. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Switch Row
open scoped Classical

structure Budget (n t b B J R c D : ℕ) : Prop where
  pos : 0 < b
  index : 1 ≤ J
  data : ∃ k C r L : ℕ, 4*k*R ≤ t ∧ k/200+2 ≤ b*n ∧
    b*B*n*(200*(2*(b*J))) ≤ C*(k+200) ∧
    0 < r ∧ 0 < L ∧ C*(4*r*L) < k ∧ b*n ≤ D*r ∧ c ≤ L ∧ c*n ≤ L*t

variable {I P G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [DecidableEq P] [AddCommGroup G] [Finite G]
  {R D n B d t b J X : ℕ} [NeZero n] {y : I → XY} {tag : P → I} {S : Finset P}

def Exit (F : Cube n →+ ZMod n × ZMod n) (a : P → G) (π : G →+ Cube n)
    (l : P → XY) (R : ℕ) (H : AddSubgroup G) (U : Finset P) (M : ℕ) :=
  2*Nat.card (spanMoves U a l R) ≤ Nat.card H ∨ Third F (π ∘ a) U M

namespace Frame
variable (f : Frame y R d)
include f

set_option maxHeartbeats 800000 in
theorem test (F : Cube n →+ ZMod n × ZMod n) (hf : Nat.card F.ker ≤ B*n)
    (a : P → G) (π : G →+ Cube n)
    (ha : ∀ p ∈ S, F (π (a p)) = reduceXY n (y (tag p)))
    (H : AddSubgroup G) (hH : spanMoves S a (y ∘ tag) R ≤ H)
    (hcap : Nat.card H ≤ b*B*n) (hπ : ∀ x ∈ H, π x ∈ F.ker)
    (htor : ∀ x ∈ H, π x = 0 → b • x = 0)
    (hb : Budget n t b B J R ((X+1)*charge (Fintype.card I) R) D)
    (hx : S.card ≤ X*n)
    (hrest : ∀ U ⊆ S, S.card ≤ U.card+t →
      (∀ i, R ≤ (U.filter fun p => tag p = i).card) ∧
      n < J * Nat.card (spanMoves U a (y ∘ tag) R)) :
    (∃ W ⊆ S, W.card ≤ t ∧ Pool a H W) ∨
      ∃ U ⊆ S, S.card ≤ U.card+2*t ∧ Exit F a π (y ∘ tag) R H U (height B D R d) := by
  classical
  obtain ⟨k,C,r,L,hk,hkn,hc,hr,hL,hC,hD,hch,hcost⟩ := hb.data
  let : Fintype H := Fintype.ofFinite H
  let v (e : Trial P) : H := if h : delta a e.2 ∈ H then ⟨_,h⟩ else 0
  have hv {e : Trial P} (he : Balanced S (y ∘ tag) R e.2) :
      H.subtype (v e) = delta a e.2 := by
    have hm : delta a e.2 ∈ H := hH (AddSubgroup.subset_closure ⟨_,he,rfl⟩)
    simp [v,hm]
  let Q := ValidPool S (y ∘ tag) R
  have spend {T} (ht : Q T) (hl : T.card ≤ 4*k) : S.card ≤ (rest S T).card+t :=
    (ValidPool.loss ht).trans (Nat.add_le_add_left ((Nat.mul_le_mul_right _ hl).trans hk) _)
  have pick (T) : ∃ A, Q T → T.card ≤ 4*k →
      ∃ s : Anchors tag (rest S T) R, A = s.trials y := by
    by_cases h : Q T ∧ T.card ≤ 4*k
    · obtain ⟨s⟩ := anchors f.size (hrest (rest S T) sdiff_subset (spend h.1 h.2)).1
      exact ⟨_,fun _ _ => ⟨s,rfl⟩⟩
    exact ⟨∅,fun ht hl => (h ⟨ht,hl⟩).elim⟩
  choose A hA using pick
  have val {T} (s : Anchors tag (rest S T) R) (e) (he : e ∈ s.trials y) :
      H.subtype (v e) = delta a e.2 := by
    have h := (s.mem.mp he).2.2.1
    exact hv ⟨h.1.trans sdiff_subset,h.2⟩
  have robust (T) (ht : Q T) (hl : T.card ≤ 4*k) :
      (A T).Nonempty ∧ (b*n)^1 ≤ b*J * Nat.card (AddSubgroup.closure (↑((A T).image v) : Set H)) := by
    obtain ⟨s,hs⟩ := hA T ht hl
    rw [hs,pow_one,mul_assoc]
    let K := AddSubgroup.closure (↑((s.trials y).image v) : Set H)
    have hn : (s.trials y).Nonempty := s.nonempty f.size
    obtain ⟨e,he⟩ := hn
    have hpos := card_pos.mpr (show (rest S T).Nonempty from ⟨_,(s.mem.mp he).1⟩)
    obtain ⟨U,hu,hloss,hle⟩ := f.exact_trials (L := 1) s a (K.map H.subtype) (s.trials y)
      (by simpa using hpos) (fun e he =>
        ⟨_,AddSubgroup.subset_closure (mem_image_of_mem v he),val s e he⟩)
    simp at hloss
    have h := hrest U (hu.trans sdiff_subset)
      ((spend ht hl).trans (Nat.add_le_add_right hloss _))
    have hsize := (h.2.trans_le (Nat.mul_le_mul_left _ (AddSubgroup.card_le_of_le hle)))
    rw [AddSubgroup.card_map_of_injective H.subtype_injective] at hsize
    exact ⟨s.nonempty f.size,Nat.mul_le_mul_left _ hsize.le⟩
  have hc' : Fintype.card H * (200^1*(2*(b*J))) ≤ C*(k+200)^1 := by
    rw [← Nat.card_eq_fintype_card,pow_one,pow_one]
    exact (Nat.mul_le_mul_right _ hcap).trans hc
  let proj := π.comp H.subtype
  rcases pool_test hb.pos kills proj
      (fun x h => Subtype.ext (htor _ x.property h))
      (by decide : 1 ≤ 3) (Nat.mul_pos hb.pos hb.index) hkn hc' hr hL hC v Q A
      (by simp [Q,ValidPool]) (by
        intro T ht hl e he
        obtain ⟨s,hs⟩ := hA T ht hl
        rw [hs] at he
        exact ValidPool.extend ht (s.mem.mp he).2.2.1 (s.mem.mp he).2.2.2)
      robust (fun _ _ => 1) (by intros; exact zero_lt_one) with
      ⟨T,ht,hl,cover⟩ | ⟨T,ht,hl,U,hU,hbad,halt⟩
  · obtain ⟨W,hw,hc,hp⟩ := ValidPool.collapse ht a H v (fun e h => hv (ht.1 e h)) cover
    exact Or.inl ⟨W,hw,hc.trans ((Nat.mul_le_mul_right _ hl).trans hk),hp⟩
  obtain ⟨s,hs⟩ := hA T ht hl
  rw [hs] at hU hbad
  simp only [sum_const,nsmul_eq_mul,mul_one] at hbad
  have hlt : L * (s.trials y \ U).card < (s.trials y).card := by exact_mod_cast hbad
  have hsmall := hlt.trans_le s.bound
  have hlow : L * (s.trials y \ U).card < L * (rest S T).card := by
    apply hsmall.trans_le
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (Nat.succ_pos X)).trans hch)
  have hlen := (card_le_card (show rest S T ⊆ S from sdiff_subset)).trans hx
  have hs' : (s.trials y \ U).card ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ hL
    apply hsmall.le.trans
    apply (Nat.mul_le_mul_right _ (hlen.trans (Nat.mul_le_mul_right _ (Nat.le_succ X)))).trans
    rwa [mul_right_comm]
  have loss {W : Finset P} (h : (rest S T).card ≤ W.card+(s.trials y \ U).card) :
      S.card ≤ W.card+2*t := by have := spend ht hl; omega
  right
  rcases halt with ⟨K,hK,hmem⟩ | ⟨g,hg,he⟩
  · obtain ⟨W,hw,hw',h⟩ := f.exact_trials s a (K.map H.subtype) U hlow
      (fun e hh => ⟨_,hmem e hh,val s e (hU hh)⟩)
    have hh := AddSubgroup.card_le_of_le h
    rw [AddSubgroup.card_map_of_injective H.subtype_injective] at hh
    exact ⟨W,hw.trans sdiff_subset,loss hw',Or.inl ((Nat.mul_le_mul_left _ hh).trans hK)⟩
  have hg' : n ≤ D * Nat.card (g.comp proj).range := by
    apply Nat.le_of_mul_le_mul_left _ hb.pos
    exact hD.trans ((Nat.mul_le_mul_left _ hg).trans_eq (by ring))
  obtain ⟨W,hw,hw',h⟩ := f.approx_trials s F hf (π ∘ a)
    (fun _ h => ha _ (mem_sdiff.mp h).1) proj (fun x => hπ _ x.property) g hg' U hlow (by
      intro e hh
      obtain ⟨z,hz,hz'⟩ := he e hh
      refine ⟨z,?_,Nat.le_of_mul_le_mul_left (hz'.trans (by rw [mul_comm r D]; exact hD)) hr⟩
      change g (π (H.subtype (v e))) = _ at hz
      rw [val s e (hU hh)] at hz
      simpa [delta] using hz)
  exact ⟨W,hw.trans sdiff_subset,loss hw',Or.inr h⟩

end Frame
end UniformCount.Columns
