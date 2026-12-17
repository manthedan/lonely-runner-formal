module

public import IntervalCubes.Sparse

/-! A Sidon atom of size at least three would lie in a proper coset.
Take the smallest subgroup with this property. Kneser's inequality
on an unfilled row charges at least |X|-1 new points there. A second
partial row contributes at least one more, exceeding the boundary budget.
Thus the atom has size two, giving a step with exactly one exit from S. -/

@[expose] public section

open Finset
open scoped Pointwise

namespace IntervalCubes.Kneser

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {S X Y H : Finset G} {a b t : G}

/-- Work in the smallest subgroup whose coset contains X. A row either
fills its coset or expands by at least |X|-1. -/
lemma row_growth (h : Sparse X) (ha : a ∈ X)
    (hs : S.Nonempty) (hx : X ⊆ {a} + period Y) (hc : S ⊆ {b} + period Y)
    (hm : ∀ Z, X ⊆ {a} + period Z → #(period Y) ≤ #(period Z))
    (hne : S + X ≠ {b+a} + period Y) :
    #S + #X ≤ #(S+X) + 1 := by
  by_contra! hn
  have hX : X.Nonempty := ⟨a,ha⟩
  have hk := kneser hs hX
  have := card_le_card (extend S (zero_period (S+X)))
  have := card_le_card (extend X (zero_period (S+X)))
  have hi := card_le_card_add_left (t := period (S+X)) hs
  have ht := h.inside (Y := S+X) (by omega) (card_pos.mpr hX) (by omega) ha
  have hp := hm _ ht
  have hb := card_le_card_add_left (t := period (S+X)) (add_nonempty.mpr ⟨hs,hX⟩)
  rw [add_period] at hb
  exact hne (eq_of_subset_of_card_le (coset_add hx hc) (by rw [card_singleton_add]; omega))

lemma PartialRow.grow (hc : PartialRow S Y b)
    (hx : X ⊆ {a} + period Y)
    (hm : ∀ Z, X ⊆ {a} + period Z → #(period Y) ≤ #(period Z)) :
    ∃ z ∈ (row S Y b + X), z ∉ S + {a} := by
  by_contra! hn
  let C := row S Y b
  have hi : X ⊆ {a} + period C := by
    intro x he
    refine in_coset.mpr (mem_period.mpr fun v hv => mem_inter.mpr ⟨?_,?_⟩)
    · rw [← add_sub_assoc]
      exact shift_mem.mp (hn _ (mem_add.mpr ⟨v,hv,x,he,rfl⟩))
    · apply in_coset.mpr
      convert period_add (in_coset.mp (mem_inter.mp hv).2) (in_coset.mp (hx he)) using 1
      abel
  have hb : b ∈ C := mem_inter.mpr ⟨hc.1,in_own b Y⟩
  have eq := eq_of_subset_of_card_le
    (inside_period (show C.Nonempty from ⟨b,hb⟩) (Y := Y) (a := b) inter_subset_right)
    (hm C hi)
  obtain ⟨t,ht,hn⟩ := hc.2
  exact hn (mem_inter.mp (show b+t ∈ C from mem_period.mp (eq.symm ▸ ht : t ∈ period C) b hb)).1

lemma Critical.no_coset (h : Critical S) (hsp : Sparse X) (ha : a ∈ X) (hc : 2 ≤ #X)
    (hl : #(S+X) < #S + #X)
    (hex : ∃ Y, #(period Y) < Fintype.card G ∧ X ⊆ {a} + period Y) : False := by
  classical
  obtain ⟨J,hj,hx⟩ := hex
  let U := univ.filter fun Y => X ⊆ {a} + period Y
  have ju : J ∈ U := by simp [U,hx]
  obtain ⟨Y,hy,hm⟩ := exists_min_image U (fun Y => #(period Y)) ⟨J,ju⟩
  have he : X ⊆ {a} + period Y := (mem_filter.mp hy).2
  have hp := (hm J ju).trans_lt hj
  have hm' : ∀ Z, X ⊆ {a} + period Z → #(period Y) ≤ #(period Z) :=
    fun Z hz => hm _ (by simp [U,hz])
  have hx' := card_le_card he
  rw [card_singleton_add] at hx'
  have hh := h.expand (hc.trans hx') hp
  have hn : ¬ (S + period Y) + {a} ⊆ S+X := by
    intro hs
    have := card_le_card hs
    rw [card_add_singleton] at this
    omega
  obtain ⟨z,hz,hnz⟩ := not_subset.mp hn
  obtain ⟨b,hb,t,ht,et⟩ := mem_add.mp (shift_mem.mp hz)
  let C := row S Y b
  have hg := row_growth hsp ha (show C.Nonempty from ⟨b,mem_inter.mpr ⟨hb,in_own b Y⟩⟩)
    he (b := b) inter_subset_right hm' (by
      intro eq
      apply hnz
      apply (add_subset_add (show C ⊆ S from inter_subset_left) Subset.rfl)
      rw [eq]
      apply in_coset.mpr
      rw [show z-(b+a) = z-a-b by abel, ← et, add_sub_cancel_left]
      exact ht)
  obtain ⟨c,pc,hnc⟩ : ∃ c, PartialRow S Y c ∧ c-b ∉ period Y := by
    obtain ⟨x,y,hx,hy,hn⟩ := h.two (hc.trans hx') hp
    by_cases q : x-b ∈ period Y
    · exact ⟨y,hy,fun e => hn (by simpa using period_sub e q)⟩
    exact ⟨x,hx,q⟩
  obtain ⟨w,hw,hw'⟩ := pc.grow he hm'
  have hwc : w ∉ C + X := by
    intro he'
    apply hnc
    have h1 := in_coset.mp (coset_add he (show C ⊆ {b} + period Y from inter_subset_right) he')
    have h2 := in_coset.mp (coset_add he
      (show row S Y c ⊆ {c} + period Y from inter_subset_right) hw)
    convert period_sub h1 h2 using 1
    abel
  have hs : (C+X) ∩ (S+{a}) ⊆ C+{a} := by
    intro v hv
    obtain ⟨hv,hs⟩ := mem_inter.mp hv
    refine shift_mem.mpr (mem_inter.mpr ⟨shift_mem.mp hs,in_coset.mpr ?_⟩)
    convert in_coset.mp (coset_add he (show C ⊆ {b} + period Y from inter_subset_right) hv) using 1
    abel
  have hs' := card_le_card hs
  have heq := card_union_add_card_inter (C+X) (S+{a})
  rw [card_add_singleton] at hs' heq
  have hlt : #((C+X) ∪ (S+{a})) < #(S+X) := by
    apply card_lt_card
    refine ⟨union_subset (add_subset_add inter_subset_left Subset.rfl)
      (add_subset_add_left (singleton_subset_iff.mpr ha)),fun hh => ?_⟩
    exact (mem_union.mp (hh (add_subset_add inter_subset_left Subset.rfl hw))).elim hwc hw'
  omega

/-- A two-element atom gives a direction with a single exit. -/
theorem Critical.step (h : Critical S) (hs : 2 ≤ #S) :
    ∃ t : G, t ≠ 0 ∧ #(S ∪ (S + {t})) ≤ #S + 1 := by
  have he : eligible S S := ⟨hs, by rw [h.sums]; have := card_add_card_compl S; omega⟩
  obtain ⟨X,hx⟩ := atom_exists he
  have hl : #(S+X) < #S + #X := by
    have := hx.opt _ he
    rw [h.sums] at this
    have := h.size
    have := card_add_card_compl S
    omega
  have ⟨hc,hg⟩ := hx.good
  have eq : #X = 2 := by
    by_contra hne
    rcases hx.split with hh|⟨x,ex⟩
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #X by omega)
      exact h.no_coset hh ha hc hl (hh.confined (by omega)
        ⟨hs,by rw [add_comm X S];exact hg⟩ (by rw [add_comm X S];omega) ha)
    · have cy : #X = #(period X) := (congrArg card ex).trans (card_singleton_add ..)
      have sy : #(S+X) = #(S+period X) := by
        calc
          _ = #(S+({x}+period X)) := congrArg (fun Z => #(S+Z)) ex
          _ = _ := by rw [add_comm ({x} : Finset G), ← add_assoc, card_add_singleton]
      have := card_le_card_add_left (t := X) (card_pos.mp (show 0 < #S by omega))
      have := h.expand (Y := X) (by omega) (by omega)
      omega
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp eq
  refine ⟨b-a,sub_ne_zero.mpr hab.symm,?_⟩
  have heq : (S ∪ (S+{b-a})) + {a} = S + {a,b} := by
    rw [union_add, add_assoc, singleton_add_singleton, sub_add_cancel,
      show ({a,b} : Finset G) = {a} ∪ {b} by simp, add_union]
  rw [← card_add_singleton _ a, heq]
  omega

end IntervalCubes.Kneser
