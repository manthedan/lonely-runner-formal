module

public import CoprimeThirds.Pieces

/-! # Kneser's addition theorem for finite abelian groups

Following Matt DeVos, "A short proof of Kneser's addition theorem for abelian
groups" (arXiv:1303.3539). We avoid a quotient by proving the weak inequality
at a fixed sumset size, then applying it to both thickenings. -/

@[expose] public section

open Finset
open scoped Pointwise

namespace CoprimeThirds.Kneser

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {R U C P A B : Finset G} {k : ℕ} {a b : G}

lemma from_good (h : Good (A+B) (A ∪ B) #(A ∩ B) C P)
    (hi : (A ∩ B).Nonempty)
    (ih : ∀ X Y : Finset G, X.Nonempty → Y.Nonempty → #(X + Y) < #(A+B) → Bound X Y) :
    #A + #B ≤ #(A+B) + #(period (A+B)) := by
  obtain ⟨D,Q,hm⟩ := minimize h
  have hcard := card_union_add_card_inter A B
  have hs := hm.size
  have hle := card_le_card hm.sub
  have hu := card_le_card (extend (A ∪ B) (zero_period Q))
  by_contra! hh
  have hd : D.Nonempty := by
    obtain ⟨x,hx⟩ := hi
    have hx' : (A ∪ B).Nonempty := ⟨x, mem_union_left _ (mem_inter.mp hx).1⟩
    have := card_le_card_add_left (t := period Q) hx'
    have := card_pos.mpr (show (A ∩ B).Nonempty from ⟨x,hx⟩)
    exact card_pos.mp (by omega)
  have hn : ¬period Q ⊆ period (A+B) := fun hq => by have := card_le_card hq; omega
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  rw [mem_period] at hx'
  push Not at hx'
  obtain ⟨s,hs',hmiss⟩ := hx'
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hs'
  exact hm.contradiction ih hd ha hb (fun hf =>
    hmiss (hf (mem_add.mpr ⟨_,mem_singleton_self _,x,hx,rfl⟩))) (by omega)

omit [Fintype G] in
lemma inter_union (A B : Finset G) : (A ∩ B) + (A ∪ B) ⊆ A + B := by
  refine add_subset_iff.mpr fun x hx y hy => ?_
  rcases mem_union.mp hy with ha | hb
  · exact mem_add.mpr ⟨y,ha,x,(mem_inter.mp hx).2,add_comm ..⟩
  · exact mem_add.mpr ⟨x,(mem_inter.mp hx).1,y,hb,rfl⟩

/-- A translate either splits the first set, or its differences are periods. -/
lemma split_or_small (hA : A.Nonempty) (B : Finset G) :
    (∃ t, (A ∩ (B + {t})).Nonempty ∧ #(A ∩ (B + {t})) < #A) ∨
    #A ≤ #(period (A+B)) := by
  by_cases he : ∃ a ∈ A, ∃ b ∈ A, ∃ y ∈ B, y + (b-a) ∉ B
  · obtain ⟨a,ha,b,hb,y,hy,hn⟩ := he
    left
    refine ⟨a-y, ⟨a,mem_inter.mpr ⟨ha,mem_add.mpr
      ⟨y,hy,_,mem_singleton_self _,by abel⟩⟩⟩, card_lt_card ⟨inter_subset_left, ?_⟩⟩
    intro h
    obtain ⟨z,hz,x,hx,heq⟩ := mem_add.mp (mem_inter.mp (h hb)).2
    rw [mem_singleton.mp hx] at heq
    apply hn
    rwa [← heq, show y + (z + (a-y) - a) = z by abel]
  right
  push Not at he
  obtain ⟨a,ha⟩ := hA
  rw [← card_singleton_add a (period (A+B))]
  apply card_le_card
  intro b hb
  refine in_coset.mpr (mem_period.mpr fun s hs => ?_)
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hs
  exact mem_add.mpr ⟨x,hx,_,he a ha b hb y hy,(add_assoc ..).symm⟩

lemma weak (hA : A.Nonempty) (hB : B.Nonempty)
    (ih : ∀ X Y : Finset G, X.Nonempty → Y.Nonempty → #(X + Y) < #(A+B) → Bound X Y) :
    #A + #B ≤ #(A+B) + #(period (A+B)) := by
  induction A using Finset.strongInductionOn generalizing B with
  | _ A rec =>
    rcases split_or_small hA B with ⟨t,hi,hlt⟩ | hs
    · let B' := B + {t}
      have eq : A+B' = (A+B) + {t} := (add_assoc ..).symm
      have ce : #(A+B') = #(A+B) := by rw [eq,card_add_singleton]
      have pe : period (A+B') = period (A+B) := by rw [eq,period_shift]
      rw [← card_add_singleton B t, ← ce, ← pe]
      have ih' : ∀ X Y : Finset G, X.Nonempty → Y.Nonempty →
          #(X+Y) < #(A+B') → Bound X Y := by rwa [ce]
      have hu : (A ∪ B').Nonempty := hA.mono subset_union_left
      have hsub := inter_union A B'
      rcases (card_le_card hsub).eq_or_lt with h | h
      · have e := eq_of_subset_of_card_le hsub h.ge
        have r := rec (A ∩ B') ⟨inter_subset_left,
          fun hc => (not_le.mpr hlt) (card_le_card hc)⟩ hi hu (by rwa [e])
        rw [e, Nat.add_comm, card_union_add_card_inter] at r
        exact r
      · have hh := ih' _ _ hi hu h
        unfold Bound at hh
        apply from_good (P := (A ∩ B') + (A ∪ B')) (C := (A ∩ B') + (A ∪ B')) _ hi ih'
        refine ⟨hsub, Subset.rfl, ?_⟩
        rw [Nat.add_comm]
        exact le_trans (Nat.add_le_add_right (card_le_card
          (extend _ (zero_period _))) _) hh
    · have := card_le_card_add_left (t := B) hA
      omega

/-- Kneser's inequality, with both summands saturated by the full stabilizer. -/
theorem kneser (hA : A.Nonempty) (hB : B.Nonempty) :
    #(A + period (A + B)) + #(B + period (A + B)) ≤ #(A + B) + #(period (A + B)) := by
  suffices ∀ n : ℕ, ∀ X Y : Finset G, X.Nonempty → Y.Nonempty → #(X+Y) = n → Bound X Y from
    this _ A B hA hB rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X Y hx hy he
    let H := period (X+Y)
    have e : (X+H) + (Y+H) = X+Y := by
      rw [add_add_add_comm, period_idem, add_period]
    have hn : H.Nonempty := ⟨0,zero_period _⟩
    have hw := weak (add_nonempty.mpr ⟨hx,hn⟩) (add_nonempty.mpr ⟨hy,hn⟩) (by
      rw [e, he]
      exact fun U V hu hv hl => ih _ hl U V hu hv rfl)
    rw [e] at hw
    exact hw

end CoprimeThirds.Kneser
