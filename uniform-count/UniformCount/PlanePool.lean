module

public import UniformCount.PlaneStage
public import UniformCount.PoolGrowth
import Mathlib.Tactic.Abel

/-! Collapse a disjoint family into a pool with a fixed initial arm
and one final arm for each target. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Switch Row
open scoped Classical

variable {P G Λ : Type} [DecidableEq P] [AddCommGroup G] [AddCommGroup Λ]
  {S : Finset P} {l : P → Λ} {R : ℕ} {T : Finset (Trial P)}

def Pool (a : P → G) (H : AddSubgroup G) (W : Finset P) :=
  ∃ L ⊆ W, ∀ x ∈ H, ∃ U ⊆ W, (∑ p ∈ U, a p) - ∑ p ∈ L, a p = x

def ValidPool (S : Finset P) (l : P → Λ) (R : ℕ) (T : Finset (Trial P)) :=
  (∀ e ∈ T, Balanced S l R e.2) ∧ (↑T : Set (Trial P)).PairwiseDisjoint fun e => e.2.used

theorem ValidPool.loss (ht : ValidPool S l R T) :
    S.card ≤ (rest S T).card + T.card*R := by
  apply card_le_card_sdiff_add_card.trans
  exact Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ (fun e he => (ht.1 e he).2.1)) _

theorem ValidPool.extend (ht : ValidPool S l R T) {e : Trial P}
    (h : Balanced (rest S T) l R e.2) (hne : e.2.used.Nonempty) :
    e ∉ T ∧ ValidPool S l R (insert e T) := by
  have hd (f) (hf : f ∈ T) : Disjoint e.2.used f.2.used :=
    disjoint_left.mpr fun _ hi hi' => (mem_sdiff.mp (h.1 hi)).2 (mem_biUnion.mpr ⟨f,hf,hi'⟩)
  refine ⟨fun he => hne.ne_empty (disjoint_self.mp (hd e he)),?_,?_⟩
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact ⟨h.1.trans sdiff_subset,h.2⟩
    exact ht.1 _ hf
  intro b hb c hc hbc
  change b ∈ insert e T at hb
  change c ∈ insert e T at hc
  rcases mem_insert.mp hb with rfl | hb
  · rcases mem_insert.mp hc with rfl | hc
    · exact (hbc rfl).elim
    exact hd _ hc
  rcases mem_insert.mp hc with rfl | hc
  · exact (hd _ (show b ∈ T from by assumption)).symm
  exact ht.2 hb hc hbc

theorem ValidPool.collapse (ht : ValidPool S l R T) (v : P → G)
    (H : AddSubgroup G) [DecidableEq H] (a : Trial P → H)
    (ha : ∀ e ∈ T, H.subtype (a e) = delta v e.2)
    (cover : ∀ x, x ∈ optional a T) :
    ∃ W ⊆ S, W.card ≤ T.card*R ∧ Pool v H W := by
  let W := T.biUnion fun e => e.2.used
  let L := T.biUnion fun e => e.2.left
  refine ⟨W,biUnion_subset.mpr fun e h => (ht.1 e h).1,
    card_biUnion_le_card_mul _ _ _ (fun e he => (ht.1 e he).2.1),
    L,biUnion_mono (fun _ _ => subset_union_left),?_⟩
  intro x hx
  obtain ⟨U,hu,he⟩ := mem_image.mp (cover ⟨x,hx⟩)
  have hut := mem_powerset.mp hu
  let arm (e : Trial P) := if e ∈ U then e.2.right else e.2.left
  have sub (e) : arm e ⊆ e.2.used := by unfold arm; split; exact subset_union_right; exact subset_union_left
  have hd : (↑T : Set (Trial P)).PairwiseDisjoint arm :=
    fun i hi j hj hne => (ht.2 hi hj hne).mono (sub i) (sub j)
  have hl : (↑T : Set (Trial P)).PairwiseDisjoint fun e => e.2.left :=
    fun _ hi _ hj hne => (ht.2 hi hj hne).mono subset_union_left subset_union_left
  refine ⟨T.biUnion arm,biUnion_mono (fun e _ => sub e),?_⟩
  have hx' : (∑ e ∈ U, delta v e.2) = x := by
    rw [sum_congr rfl (fun e h => (ha e (hut h)).symm),← map_sum,he]; rfl
  unfold L
  rw [sum_biUnion hd,sum_biUnion hl,← hx',← sum_sub_distrib]
  conv_rhs => lhs; rw [← inter_eq_right.mpr hut]
  rw [← sum_ite_mem]
  exact sum_congr rfl fun e _ => by by_cases h : e ∈ U <;> simp [arm,h,delta]

theorem span_mono {U : Finset P} (a : P → G) (hu : U ⊆ S) :
    spanMoves U a l R ≤ spanMoves S a l R := by
  apply AddSubgroup.closure_mono
  rintro x ⟨e,h,rfl⟩
  exact ⟨e,⟨h.1.trans hu,h.2⟩,rfl⟩

theorem span_map {W : Type} [AddCommGroup W] (S : Finset P) (a : P → G)
    (l : P → Λ) (R : ℕ) (π : G →+ W) :
    (spanMoves S a l R).map π = spanMoves S (π ∘ a) l R := by
  unfold spanMoves
  rw [AddMonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨e,h,rfl⟩,rfl⟩
    exact ⟨e,h,by simp [delta]⟩
  rintro ⟨e,h,rfl⟩
  exact ⟨_,⟨e,h,rfl⟩,by simp [delta]⟩

end UniformCount.Columns
