module

public import IntervalCubes.Kneser

/-! A two-atom is a set of at least two elements minimizing the boundary
among sets that leave at least two elements outside the sumset, with ties
broken by cardinality. Comparing it with the reflected exterior gives
the size estimate needed to intersect two translates. Distinct translates
meet in at most one point, so the atom is either a coset or a Sidon set. -/

@[expose] public section

open Finset
open scoped Pointwise

namespace IntervalCubes.Kneser

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {S X Y H : Finset G} {a b t : G}

def eligible (S X : Finset G) : Prop :=
  2 ≤ #X ∧ #(S + X) + 2 ≤ Fintype.card G

/-- Minimize boundary first and cardinality second. -/
structure Atom (S X : Finset G) : Prop where
  good : eligible S X
  opt : ∀ Y, eligible S Y → #(S+X) + #Y ≤ #(S+Y) + #X
  small : ∀ Y, eligible S Y → #(S+Y) + #X ≤ #(S+X) + #Y → #X ≤ #Y

lemma atom_exists (h : eligible S X) : ∃ Y, Atom S Y := by
  classical
  let U := univ.filter (eligible S)
  let f := fun Y => (#(S + Y) : ℤ) - #Y
  obtain ⟨B,hb,ho⟩ := exists_min_image U f ⟨X, by simp [U,h]⟩
  obtain ⟨Y,hy,hm⟩ := exists_min_image (U.filter fun Y => f Y = f B) card
    ⟨B, by simp [hb]⟩
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  refine ⟨Y,(mem_filter.mp hy).2, ?_, ?_⟩
  · intro Z hz
    have := ho Z (by simp [U,hz])
    unfold f at *
    omega
  · intro Z hz hl
    apply hm
    have hi : Z ∈ U := by simp [U,hz]
    have := ho Z hi
    refine mem_filter.mpr ⟨hi,?_⟩
    unfold f at *
    omega

lemma Atom.half (h : Atom S X) : #(S+X) + #X ≤ Fintype.card G := by
  let Y := -((S+X)ᶜ)
  have cy : #Y = Fintype.card G - #(S+X) := by simp [Y,card_compl]
  have sub : S+Y ⊆ (-X)ᶜ := by
    refine add_subset_iff.mpr fun s hs y hy => mem_compl.mpr fun he => ?_
    obtain ⟨x,hx,e⟩ := mem_neg.mp he
    obtain ⟨z,hz,rfl⟩ := mem_neg.mp hy
    exact mem_compl.mp hz (mem_add.mpr ⟨s,hs,x,hx, by rw [← neg_neg x,e]; abel⟩)
  have cl := card_le_card sub
  rw [card_compl, card_neg] at cl
  have := card_le_univ X
  have ⟨_,_⟩ := h.good
  have := h.small Y ⟨by omega, by omega⟩ (by omega)
  omega

omit [Fintype G] in
lemma shift_mem : t ∈ X + {a} ↔ t - a ∈ X := by
  rw [add_comm]
  exact in_coset

lemma Atom.rigid (h : Atom S X) (ht : 2 ≤ #(X ∩ (X + {t}))) : t ∈ period X := by
  by_contra hn
  let Y := X + {t}
  have cy : #Y = #X := card_add_singleton ..
  have sy : #(S+Y) = #(S+X) := by unfold Y; rw [← add_assoc, card_add_singleton]
  have cl : #(X ∩ Y) < #X := by
    apply card_lt_card
    refine ⟨inter_subset_left, fun hs => hn ?_⟩
    have eq := eq_of_subset_of_card_le (show X ⊆ Y from
      fun _ hx => (mem_inter.mp (hs hx)).2) cy.le
    exact mem_period.mpr fun s hs => (show Y ⊆ X from eq.ge)
      (mem_add.mpr ⟨s,hs,t,mem_singleton_self _,rfl⟩)
  have sub : S + (X ∩ Y) ⊆ (S+X) ∩ (S+Y) :=
    subset_inter (add_subset_add Subset.rfl inter_subset_left)
      (add_subset_add Subset.rfl inter_subset_right)
  have hi : eligible S (X ∩ Y) :=
    ⟨ht, (Nat.add_le_add_right (card_le_card (sub.trans inter_subset_left)) _).trans h.good.2⟩
  have ci : #(S+X) + #(X ∩ Y) < #(S+(X ∩ Y)) + #X :=
    lt_of_not_ge fun he => cl.not_ge (h.small _ hi he)
  have := card_le_card sub
  have := card_union_add_card_inter X Y
  have := card_union_add_card_inter (S+X) (S+Y)
  have := h.half
  change 2 ≤ #(X ∩ Y) at ht
  have hu : eligible S (X ∪ Y) := ⟨by omega, by rw [add_union]; omega⟩
  have := h.opt _ hu
  rw [add_union] at this
  omega

def Sparse (X : Finset G) : Prop := ∀ a b : G, a ≠ b → #((X+{a}) ∩ (X+{b})) ≤ 1

lemma Atom.split (h : Atom S X) :
    Sparse X ∨ ∃ x : G, X = {x} + period X := by
  by_cases hp : ∃ t ∈ period X, t ≠ 0
  · obtain ⟨t,ht,hne⟩ := hp
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #X from lt_of_lt_of_le (by decide) h.good.1)
    right
    refine ⟨x,Subset.antisymm (fun y hy => in_coset.mpr (h.rigid ?_)) ?_⟩
    · apply one_lt_card.mpr
      refine ⟨y, mem_inter.mpr ⟨hy,shift_mem.mpr (by simpa)⟩,y+t,
        mem_inter.mpr ⟨mem_period.mp ht y hy,shift_mem.mpr ?_⟩, by simpa using hne⟩
      rw [show y+t-(y-x) = x+t by abel]
      exact mem_period.mp ht x hx
    · intro y hy
      simpa using mem_period.mp (in_coset.mp hy) x hx
  · left
    intro a b hn
    by_contra! hc
    apply hp
    refine ⟨b-a,h.rigid ?_, sub_ne_zero.mpr hn.symm⟩
    refine le_trans hc (card_le_card_of_injOn (fun z => z-a) ?_ (fun _ _ _ _ e => sub_left_injective e))
    intro z hz
    obtain ⟨hz,hw⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨shift_mem.mp hz,shift_mem.mpr (by simpa using shift_mem.mp hw)⟩

end IntervalCubes.Kneser
