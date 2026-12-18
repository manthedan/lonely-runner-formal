module

public import UniformCount.RowExchange
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-! Testing a bounded family per position avoids probabilities on tuples
of distinct positions. The first coordinate records whom to charge. -/

@[expose] public section
noncomputable section
namespace UniformCount.Row
open Finset Switch
open scoped Classical

variable {I V : Type} [DecidableEq I] [AddCommGroup V] {B w D : ℕ}
  {y : I → ℤ} {S : Finset I}

abbrev Trial (I : Type) := I × Switch I

def cost (B : ℕ) := 2^(2*B+3) * 2^(2*B+3)

namespace Samples
variable (s : Samples y w B S)

def trials := S.biUnion fun i =>
  (((s.localSet i).powerset ×ˢ (s.localSet i).powerset).image
    (fun p => (i, (⟨p.1,p.2⟩ : Switch I)))).filter fun a => Move y w a.2

theorem mem_trials {a : Trial I} : a ∈ s.trials ↔
    a.1 ∈ S ∧ Move y w a.2 ∧ a.2.used ⊆ s.localSet a.1 := by
  rcases a with ⟨i,⟨l,r⟩⟩
  constructor
  · intro h
    obtain ⟨j,hj,hh⟩ := mem_biUnion.mp h
    obtain ⟨hh,hm⟩ := mem_filter.mp hh
    obtain ⟨⟨t,u⟩,ht,he⟩ := mem_image.mp hh
    simp only [Prod.mk.injEq,Switch.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact ⟨hj,hm,union_subset (mem_powerset.mp (mem_product.mp ht).1)
      (mem_powerset.mp (mem_product.mp ht).2)⟩
  · rintro ⟨hi,hm,hs⟩
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_image.mpr ⟨(l,r),mem_product.mpr
      ⟨mem_powerset.mpr (subset_union_left.trans hs),mem_powerset.mpr (subset_union_right.trans hs)⟩,
      rfl⟩,hm⟩⟩

theorem bound (hw : w ≤ B) : s.trials.card ≤ S.card * cost B := by
  apply card_biUnion_le_card_mul
  intro i hi
  apply (card_filter_le ..).trans
  apply card_image_le.trans
  rw [card_product,card_powerset]
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (s.local_size hw hi)
  exact Nat.mul_le_mul this this

theorem nonempty : s.trials.Nonempty :=
  ⟨(s.pivot,⟨{s.pivot},{s.pivot}⟩),s.mem_trials.mpr ⟨s.hp,Or.inl ⟨_,_,s.yp,s.yp,rfl⟩,
    by simp [used,localSet]⟩⟩

theorem retain {L : ℕ} (hw : w ≤ B) (α : ℤ →+ V) (v : I → V) (A : Finset (Trial I))
    (h : L * (s.trials \ A).card ≤ s.trials.card)
    (hg : ∀ a ∈ A, Near α D (delta v a.2)) :
    ∃ U ⊆ S, L * (S.card-U.card) ≤ S.card * cost B ∧
      ∀ i ∈ U, s.Good α D v i := by
  let bad := (s.trials \ A).image Prod.fst
  refine ⟨S \ bad,sdiff_subset,?_,?_⟩
  · have := card_le_card_sdiff_add_card (s := S) (t := bad)
    exact (Nat.mul_le_mul_left L ((show S.card-(S \ bad).card ≤ bad.card by omega).trans
      card_image_le)).trans (h.trans (s.bound hw))
  intro i hi e hm hs
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  apply hg (i,e)
  by_contra he
  exact hn (mem_image.mpr ⟨(i,e),mem_sdiff.mpr ⟨s.mem_trials.mpr ⟨hi,hm,hs⟩,he⟩,rfl⟩)

theorem coherent (hw : w ≤ B) (hy : ∀ i ∈ S, (y i).natAbs ≤ B)
    {U : Finset I} (hu : U ⊆ S) (v : I → V)
    (h : ∀ i ∈ U, s.Good 0 D v i) : Coherent y w v U (v s.pivot) := by
  have hh (i) (hi : i ∈ U) := s.compare hw (hu hi) (hy i (hu hi)) (h i hi)
  refine ⟨fun i hi he => sub_eq_zero.mp (near_bot ((hh i hi).2.2 he)),?_,
    fun i hi => sub_eq_zero.mp (near_bot (hh i hi).2.1)⟩
  intro i hi j hj he
  rw [sub_eq_zero.mp (near_bot (hh i hi).1),sub_eq_zero.mp (near_bot (hh j hj).1),he]

end Samples

def Valid (y : I → ℤ) (w B : ℕ) (S : Finset I) (T : Finset (Trial I)) :=
  (∀ a ∈ T, Move y w a.2 ∧ a.2.used ⊆ S ∧ a.2.used.card ≤ 2*B+3) ∧
  (↑T : Set (Trial I)).PairwiseDisjoint fun a => a.2.used

def rest (S : Finset I) (T : Finset (Trial I)) := S \ T.biUnion fun a => a.2.used

theorem Valid.extend {T : Finset (Trial I)} (ht : Valid y w B S T)
    (s : Samples y w B (rest S T)) (hw : w ≤ B) {a : Trial I} (ha : a ∈ s.trials) :
    a ∉ T ∧ Valid y w B S (insert a T) := by
  obtain ⟨hi,hm,hs⟩ := s.mem_trials.mp ha
  have hsub := hs.trans (s.local_sub hi)
  have hd (b) (hb : b ∈ T) : Disjoint a.2.used b.2.used :=
    disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hsub hi)).2 (mem_biUnion.mpr ⟨b,hb,hi'⟩)
  have hne : a.2.used.Nonempty := by
    have hx : ∀ e, Move y w e → e.used.Nonempty := by
      intro e he
      rcases he with ⟨_,_,_,_,rfl⟩ | ⟨z,R,P,hz,hc,hc',_,_,rfl⟩
      · simp [used]
      have : R.Nonempty ∨ P.Nonempty := by rw [← card_pos,← card_pos]; omega
      split <;> simp [used] <;> tauto
    exact hx _ hm
  refine ⟨fun h => hne.ne_empty (disjoint_self.mp (hd _ h)),?_,?_⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact ⟨hm,hsub.trans sdiff_subset,(card_le_card hs).trans (s.local_size hw hi)⟩
    exact ht.1 b hb
  intro b hb c hc hbc
  change b ∈ insert a T at hb
  change c ∈ insert a T at hc
  rcases mem_insert.mp hb with h | hb
  · subst b
    rcases mem_insert.mp hc with h | hc
    · exact (hbc h.symm).elim
    exact hd _ hc
  rcases mem_insert.mp hc with h | hc
  · subst c; exact (hd _ hb).symm
  exact ht.2 hb hc hbc

theorem Valid.loss {T : Finset (Trial I)} (ht : Valid y w B S T) :
    S.card ≤ (rest S T).card + T.card*(2*B+3) := by
  apply card_le_card_sdiff_add_card.trans
  exact Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ (fun a ha => (ht.1 a ha).2.2)) _

end UniformCount.Row
