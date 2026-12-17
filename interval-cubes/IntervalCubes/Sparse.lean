module

public import IntervalCubes.Rows

/-! Take a second atom, now for a Sidon set X. Three translates of X
already cover at least 2|X| elements when |X| ≥ 3. Applying this counting
argument in both directions forces the second atom to be a coset.
X then lies inside one coset of a proper subgroup. -/

@[expose] public section

open Finset
open scoped Pointwise

namespace IntervalCubes.Kneser

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {S X Y H : Finset G} {a b t : G}

omit [Fintype G] in
lemma Sparse.three (h : Sparse X) (hs : 3 ≤ #Y) (hx : 3 ≤ #X) :
    2 * #X ≤ #(X+Y) := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp hs
  have sub : (X+{a}) ∪ (X+{b}) ∪ (X+{c}) ⊆ X+Y := union_subset
    (union_subset (add_subset_add_left (singleton_subset_iff.mpr ha))
      (add_subset_add_left (singleton_subset_iff.mpr hb)))
    (add_subset_add_left (singleton_subset_iff.mpr hc))
  have hi := card_union_add_card_inter (X+{a}) (X+{b})
  have hj := card_union_add_card_inter ((X+{a}) ∪ (X+{b})) (X+{c})
  rw [union_inter_distrib_right] at hj
  have := card_union_le ((X+{a}) ∩ (X+{c})) ((X+{b}) ∩ (X+{c}))
  have := card_le_card sub
  have := h a b hab
  have := h a c hac
  have := h b c hbc
  simp only [card_add_singleton] at hi hj
  omega

omit [Fintype G] in
lemma Sparse.two (h : Sparse X) (hs : 2 ≤ #Y) : 2 * #X ≤ #(X+Y) + 1 := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hs
  have sub : (X+{a}) ∪ (X+{b}) ⊆ X+Y := union_subset
    (add_subset_add_left (singleton_subset_iff.mpr ha))
    (add_subset_add_left (singleton_subset_iff.mpr hb))
  have hi := card_union_add_card_inter (X+{a}) (X+{b})
  rw [card_add_singleton,card_add_singleton] at hi
  have := card_le_card sub
  have := h a b hab
  omega

lemma Sparse.inside (h : Sparse X) (hs : 2 ≤ #(period Y)) (hx : 0 < #X)
    (hl : #(X+period Y) < #X + #(period Y)) (ha : a ∈ X) : X ⊆ {a} + period Y := by
  have hu := h.two hs
  have he := Nat.eq_of_dvd_of_lt_two_mul
    (show #(X+period Y) ≠ 0 by omega) (dvd_thickening X Y) (by omega)
  have eq := eq_of_subset_of_card_le (show ({a} : Finset G) + period Y ⊆ X + period Y from
    add_subset_add (singleton_subset_iff.mpr ha) Subset.rfl) (by rw [card_singleton_add,he])
  rw [eq]
  exact extend _ (zero_period _)

lemma Sparse.confined (h : Sparse X) (hx : 3 ≤ #X) (he : eligible X S)
    (hl : #(X+S) < #X + #S) (ha : a ∈ X) :
    ∃ Y, #(period Y) < Fintype.card G ∧ X ⊆ {a} + period Y := by
  obtain ⟨Y,hy⟩ := atom_exists he
  have := hy.opt _ he
  have ⟨h1,h2⟩ := hy.good
  have small : #(X+Y) < #X + #Y := by omega
  rcases hy.split with hh|⟨y,ey⟩
  · have := hh.two (Y := X) (by omega)
    rw [add_comm Y] at this
    have := h.two h1
    have := h.three (Y := Y) (by omega) hx
    omega
  · have cy : #Y = #(period Y) := by
      calc
        _ = #({y} + period Y) := congrArg card ey
        _ = _ := card_singleton_add ..
    have eq : #(X+Y) = #(X+period Y) := by
      calc
        _ = #(X+({y}+period Y)) := congrArg (fun Z => #(X+Z)) ey
        _ = _ := by rw [add_comm ({y} : Finset G), ← add_assoc, card_add_singleton]
    have := card_le_card_add_left (t := Y) (card_pos.mp (show 0 < #X by omega))
    exact ⟨Y,by omega,h.inside (by omega) (by omega) (by omega) ha⟩

lemma coset_add (hx : X ⊆ {a} + period Y) (hs : S ⊆ {b} + period Y) :
    S + X ⊆ {b+a} + period Y := by
  apply add_subset_iff.mpr
  intro s h1 x h2
  apply in_coset.mpr
  convert period_add (in_coset.mp (hs h1)) (in_coset.mp (hx h2)) using 1
  abel

lemma inside_period (hs : S.Nonempty) (h : S ⊆ {a} + period Y) :
    period S ⊆ period Y := by
  obtain ⟨s,hs⟩ := hs
  intro t ht
  simpa using period_sub (in_coset.mp (h (mem_period.mp ht s hs))) (in_coset.mp (h hs))

end IntervalCubes.Kneser
