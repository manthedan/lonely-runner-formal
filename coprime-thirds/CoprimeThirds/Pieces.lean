module

public import CoprimeThirds.Convergent

/-! The two crossed pairs of fibres in DeVos's proof. -/

@[expose] public section

open Finset
open scoped Pointwise

namespace CoprimeThirds.Kneser

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {R U C P A B : Finset G} {k : ℕ} {a b : G}

omit [Fintype G] in
lemma crossed {J V W : Finset G}
    (h : #((A ∩ V) + J) + #((B ∩ W) + J) < #(((A ∪ B) ∩ V) + J)) :
    (B ∩ V).Nonempty ∧ V ≠ W := by
  have ht : ((A ∪ B) ∩ V) + J ⊆ ((A ∩ V) + J) ∪ ((B ∩ V) + J) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨hx,hv⟩ := mem_inter.mp hx
    rcases mem_union.mp hx with ha | hb
    · exact mem_union_left _ (mem_add.mpr ⟨x,mem_inter.mpr ⟨ha,hv⟩,y,hy,rfl⟩)
    · exact mem_union_right _ (mem_add.mpr ⟨x,mem_inter.mpr ⟨hb,hv⟩,y,hy,rfl⟩)
  have hl := (card_le_card ht).trans (card_union_le ..)
  have hc : #((B ∩ W) + J) < #((B ∩ V) + J) := by omega
  exact ⟨(add_nonempty.mp (card_pos.mp (by omega : 0 < #((B ∩ V) + J)))).1,
    fun he => by rw [he] at hc; exact lt_irrefl _ hc⟩

omit [Fintype G] [AddCommGroup G] in
lemma two_cosets {V W F : Finset G} (hd : Disjoint V W)
    (hu : A ∪ B ⊆ F) (hv : V ⊆ F) (hw : W ⊆ F) :
    #V + #W + #(A ∪ B) ≤ #F + (#(A ∩ V) + #(B ∩ V) + (#(A ∩ W) + #(B ∩ W))) := by
  have ht : (V ∪ W) ∩ (A ∪ B) ⊆ ((A ∩ V) ∪ (B ∩ V)) ∪ ((A ∩ W) ∪ (B ∩ W)) := by
    intro x hx
    simp only [mem_union, mem_inter] at *
    tauto
  have hl := (card_le_card ht).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) (card_union_le ..)))
  have hh := card_le_card (union_subset (union_subset hv hw) hu)
  rw [← card_union_of_disjoint hd, ← card_union_add_card_inter]
  exact Nat.add_le_add hh hl

omit [Fintype G] in
lemma fibres {H : Finset G} (h : H + H = H) :
    (A ∩ ({a} + H)) + (B ∩ ({b} + H)) ⊆ {a+b} + H := by
  refine add_subset_iff.mpr fun x hx y hy => in_coset.mpr ?_
  rw [show x+y-(a+b) = (x-a)+(y-b) by abel, ← h]
  exact mem_add.mpr ⟨_,in_coset.mp (mem_inter.mp hx).2,_,in_coset.mp (mem_inter.mp hy).2,rfl⟩

lemma Minimal.contradiction (hm : Minimal (A+B) (A ∪ B) k C P)
    (ih : ∀ X Y : Finset G, X.Nonempty → Y.Nonempty → #(X + Y) < #(A+B) → Bound X Y)
    (hC : C.Nonempty) (ha : a ∈ A) (hb : b ∈ B)
    (hmiss : ¬ ({a+b} : Finset G) + period P ⊆ A + B)
    (hbad : #(A+B) < #(A ∪ B) + k) : False := by
  let V := ({a} : Finset G) + period P
  let W := ({b} : Finset G) + period P
  have hV : a ∈ V := in_own a P
  have hW : b ∈ W := in_own b P
  have ha' := mem_union_left B ha
  have hb' := mem_union_right A hb
  obtain ⟨hj, h₁, h₂, h₃⟩ := hm.piece ih hC
    (show (A ∩ V).Nonempty from ⟨a, mem_inter.mpr ⟨ha,hV⟩⟩)
    (show (B ∩ W).Nonempty from ⟨b, mem_inter.mpr ⟨hb,hW⟩⟩)
    (add_subset_add inter_subset_left inter_subset_left) (fibres (period_idem P)) hmiss
  have c₁ := coset_count hj ha' (fun _ hx _ hy => period_sub hx (hj hy))
  have c₂ := coset_count hj hb' (fun _ hx _ hy => period_sub hx (hj hy))
  let J := period ((A ∩ V) + (B ∩ W))
  have ca : #((A ∩ V) + J) + #((B ∩ W) + J) < #(((A ∪ B) ∩ V) + J) :=
    Nat.lt_of_add_lt_add_left (by
      rw [Nat.add_comm _ (#((A ∪ B) + period P))] at h₂
      exact lt_of_lt_of_le h₂ c₁)
  obtain ⟨hbv,hne⟩ := crossed ca
  have cb : #((B ∩ W) + J) + #((A ∩ V) + J) < #(((B ∪ A) ∩ W) + J) := by
    rw [union_comm B A, Nat.add_comm]
    exact Nat.lt_of_add_lt_add_left (by
      rw [Nat.add_comm _ (#((A ∪ B) + period P))] at h₂
      exact lt_of_lt_of_le h₂ c₂)
  have haw := (crossed cb).1
  obtain ⟨_, h₄, _, h₅⟩ := hm.piece ih hC haw hbv
    (add_subset_add inter_subset_left inter_subset_left) (fibres (period_idem P))
    (by rwa [add_comm b a])
  have hc := two_cosets (coset_disjoint hne) (extend (A ∪ B) (zero_period P))
    (add_subset_add_right (singleton_subset_iff.mpr ha'))
    (add_subset_add_right (singleton_subset_iff.mpr hb'))
  rw [card_singleton_add, card_singleton_add] at hc
  have lim := hm.size
  dsimp [V,W] at h₁ h₃ h₄ h₅
  omega

end CoprimeThirds.Kneser
