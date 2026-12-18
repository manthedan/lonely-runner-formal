module

public import UniformCount.PlaneCorrection
public import UniformCount.RowSamples
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-! A common sample of R anchors in every class. Test all balanced
moves on the anchors and swaps to each position. Repeating the anchor
tests at every position makes a single exceptional budget suffice. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Switch Row
open scoped Classical

variable {I P G : Type} [Fintype I] [DecidableEq I] [DecidableEq P] [AddCommGroup G]
  {R D L : ℕ} {y : I → XY} {tag : P → I} {S : Finset P}

structure Anchors (tag : P → I) (S : Finset P) (R : ℕ) where
  C : I → Finset P
  sub : ∀ i, C i ⊆ S.filter fun p => tag p = i
  size : ∀ i, (C i).card = R
  c : I → P
  hc : ∀ i, c i ∈ C i

omit [Fintype I] [DecidableEq P] in
theorem anchors (hR : 2 ≤ R) (hs : ∀ i, R ≤ (S.filter fun p => tag p = i).card) :
    Nonempty (Anchors tag S R) := by
  choose C hC hs' using fun i => exists_subset_card_eq (hs i)
  choose c hc using fun i => (card_pos.mp (by rw [hs']; omega : 0 < (C i).card) : ∃ p, p ∈ C i)
  exact ⟨⟨C,hC,hs',c,hc⟩⟩

def charge (k R : ℕ) := 2^(k*R+1) * 2^(k*R+1)

namespace Anchors
variable (s : Anchors tag S R)
def core := univ.biUnion s.C

omit [Fintype I] [DecidableEq P] in
theorem inside {i : I} {p : P} (h : p ∈ s.C i) : p ∈ S ∧ tag p = i :=
  mem_filter.mp (s.sub _ h)

theorem sub_core : s.core ⊆ S := biUnion_subset.mpr fun _ _ _ h => (s.inside h).1

noncomputable def trials (y : I → XY) := S.biUnion fun p =>
  let W := (insert p s.core).powerset
  ((W ×ˢ W).image fun t => (p,(⟨t.1,t.2⟩ : Switch P))).filter fun e =>
    Balanced S (y ∘ tag) R e.2 ∧ e.2.used.Nonempty

theorem mem {e : Trial P} : e ∈ s.trials y ↔ e.1 ∈ S ∧
    e.2.used ⊆ insert e.1 s.core ∧ Balanced S (y ∘ tag) R e.2 ∧ e.2.used.Nonempty := by
  rcases e with ⟨p,⟨l,r⟩⟩
  constructor
  · intro h
    obtain ⟨j,hj,hh⟩ := mem_biUnion.mp h
    obtain ⟨hh,hm⟩ := mem_filter.mp hh
    obtain ⟨⟨t,u⟩,ht,he⟩ := mem_image.mp hh
    simp only [Prod.mk.injEq,Switch.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact ⟨hj,union_subset (mem_powerset.mp (mem_product.mp ht).1)
      (mem_powerset.mp (mem_product.mp ht).2),hm⟩
  · rintro ⟨hi,hs,hm⟩
    exact mem_biUnion.mpr ⟨p,hi,mem_filter.mpr ⟨mem_image.mpr ⟨(l,r),mem_product.mpr
      ⟨mem_powerset.mpr (subset_union_left.trans hs),mem_powerset.mpr (subset_union_right.trans hs)⟩,
      rfl⟩,hm⟩⟩

theorem nonempty [Nonempty I] (hR : 2 ≤ R) : (s.trials y).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨p,hp,hne⟩ := exists_mem_ne (show 1 < (s.C i).card by rw [s.size]; omega) (s.c i)
  have h := s.inside hp
  have h' := s.inside (s.hc i)
  refine ⟨(p,⟨{p},{s.c i}⟩),s.mem.mpr ⟨h.1,?_,⟨?_,?_,?_,?_⟩,?_⟩⟩
  · simp [used,show s.c i ∈ s.core from mem_biUnion.mpr ⟨_,mem_univ _,s.hc i⟩]
  · simp [used,insert_subset_iff,h.1,h'.1]
  · exact (card_union_le ..).trans (by simpa using hR)
  · simp [hne]
  · simp [delta,h.2,h'.2]
  · simp [used]

theorem bound : (s.trials y).card ≤ S.card * charge (Fintype.card I) R := by
  apply card_biUnion_le_card_mul
  intro p _
  apply (card_filter_le ..).trans
  apply card_image_le.trans
  rw [card_product,card_powerset]
  have h : s.core.card ≤ Fintype.card I * R := by
    simpa [core] using card_biUnion_le_card_mul univ s.C R (fun i _ => (s.size i).le)
  have := Nat.pow_le_pow_right (by decide : 0 < 2)
    ((card_insert_le p s.core).trans (Nat.succ_le_succ h))
  exact Nat.mul_le_mul this this

/-- Simultaneous control on the retained positions and the class relations. -/
theorem retain [Nonempty I] (hR : 2 ≤ R) (α : ℤ →+ G) (a : P → G)
    (T : Finset (Trial P)) (hl : L * ((s.trials y) \ T).card < L * S.card)
    (hg : ∀ e ∈ T, Near α D (delta a e.2)) :
    ∃ U ⊆ S, S.card ≤ U.card + (s.trials y \ T).card ∧
      ∃ c : I → G, (∀ p ∈ U, Near α D (a p - c (tag p))) ∧
        ∀ z, eval y z = 0 → weight z ≤ R → Near α (D+(R*D+R*D)) (eval c z) := by
  let bad := (s.trials y \ T).image Prod.fst
  let U := S \ bad
  have hloss := card_le_card_sdiff_add_card (s := S) (t := bad)
  have hbad : bad.card ≤ (s.trials y \ T).card := card_image_le
  have hx := lt_of_mul_lt_mul_left hl (Nat.zero_le L)
  obtain ⟨x,hx⟩ := card_pos.mp (by unfold U; omega : 0 < U.card)
  have good (p) (hp : p ∈ U) (e : Switch P) (hs : e.used ⊆ insert p s.core)
      (hb : Balanced S (y ∘ tag) R e) : Near α D (delta a e) := by
    rcases e.used.eq_empty_or_nonempty with he | he
    · simp [used] at he
      exact ⟨0,by simp [delta,he],Nat.zero_le _⟩
    apply hg (p,e)
    by_contra hn
    exact (mem_sdiff.mp hp).2 (mem_image.mpr ⟨(p,e),mem_sdiff.mpr
      ⟨s.mem.mpr ⟨(mem_sdiff.mp hp).1,hs,hb,he⟩,hn⟩,rfl⟩)
  let c := a ∘ s.c
  have point (p) (hp : p ∈ U ∨ p ∈ s.core) : Near α D (a p - c (tag p)) := by
    have hs : p ∈ S := hp.elim (fun h => (mem_sdiff.mp h).1) (fun h => s.sub_core h)
    have hh := s.inside (s.hc (tag p))
    by_cases he : p = s.c (tag p)
    · exact ⟨0,by unfold c; rw [Function.comp_apply,← he,sub_self,map_zero],Nat.zero_le _⟩
    have ha : s.c (tag p) ∈ s.core := mem_biUnion.mpr ⟨_,mem_univ _,s.hc _⟩
    let e : Switch P := ⟨{s.c (tag p)},{p}⟩
    have hb : Balanced S (y ∘ tag) R e := by
      refine ⟨by simp [e,used,insert_subset_iff,hs,hh.1],(card_union_le ..).trans (by simpa [e] using hR),
        by simp [e,Ne.symm he],by simp [delta,e,hh.2]⟩
    have h : Near α D (delta a e) := by
      rcases hp with hp | hp
      · exact good p hp e (by simp [e,used,insert_subset_iff,ha]) hb
      exact good x hx e (by simp [e,used,insert_subset_iff,ha,hp]) hb
    simpa [delta,e,c] using h
  refine ⟨U,sdiff_subset,hloss.trans (Nat.add_le_add_left hbad _),c,
    fun p hp => point p (.inl hp),?_⟩
  intro z hz hw
  have hd : Pairwise (Function.onFun Disjoint s.C) := fun _ _ hij =>
    disjoint_left.mpr fun _ hp hq => hij ((s.inside hp).2.symm.trans (s.inside hq).2)
  obtain ⟨e,hs,he,hdis,hev⟩ := realize_relation s.C hd z (fun i =>
    (single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (hw.trans_eq (s.size i).symm))
  have hb : Balanced S (y ∘ tag) R e := ⟨hs.trans s.sub_core,he.le.trans hw,hdis,
    (hev _ y (fun i p hp => congrArg y (s.inside hp).2)).trans hz⟩
  have near (W : Finset P) (h : W ⊆ e.used) :
      Near α (R*D) (∑ p ∈ W, (a p - c (tag p))) :=
    (Near.sum W _ (fun p hp => point _ (.inr (hs (h hp))))).mono
      (Nat.mul_le_mul_right _ ((card_le_card h).trans hb.2.1))
  rw [← hev (c ∘ tag) c (fun i p hp => congrArg c (s.inside hp).2)]
  have herr := (near _ subset_union_right).sub (near _ subset_union_left)
  simp only [sum_sub_distrib] at herr
  convert (good x hx e (hs.trans (subset_insert ..)) hb).sub herr using 1
  simp only [delta,Function.comp_apply]
  abel

end Anchors
end UniformCount.Columns
