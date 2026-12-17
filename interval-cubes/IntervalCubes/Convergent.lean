module

public import IntervalCubes.Periods

/-! Minimal convergents after DeVos (arXiv:1303.3539). -/

@[expose] public section

open Finset
open scoped Pointwise

namespace IntervalCubes.Kneser

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {R U C P A B : Finset G} {k : ℕ} {a b : G}

def Bound (A B : Finset G) : Prop :=
  #(A + period (A + B)) + #(B + period (A + B)) ≤ #(A + B) + #(period (A + B))

structure Good (R U : Finset G) (k : ℕ) (C P : Finset G) : Prop where
  sub : C ⊆ R
  stable : period P ⊆ period C
  size : #(U + period P) + k ≤ #C + #(period P)

structure Minimal (R U : Finset G) (k : ℕ) (C P : Finset G) : Prop extends Good R U k C P where
  least : ∀ D Q, Good R U k D Q → #(period P) ≤ #(period Q)

lemma minimize (h : Good R U k C P) : ∃ D Q, Minimal R U k D Q := by
  classical
  let f : Finset G × Finset G → ℕ := fun p => #(period p.2)
  let T := univ.filter fun p : Finset G × Finset G => Good R U k p.1 p.2
  obtain ⟨⟨D,Q⟩, ht, hl⟩ := exists_min_image T f
    ⟨(C,P), mem_filter.mpr ⟨mem_univ _, h⟩⟩
  exact ⟨D,Q,(mem_filter.mp ht).2, fun X Y hxy => hl (X,Y)
    (mem_filter.mpr ⟨mem_univ _, hxy⟩)⟩

omit [Fintype G] in
lemma coset_count {H J : Finset G} (hj : J ⊆ H) (ha : a ∈ U)
    (hH : ∀ x ∈ H, ∀ y ∈ J, x - y ∈ H) :
    #H + #(U + J) ≤ #(U + H) + #((U ∩ ({a} + H)) + J) := by
  let V := ({a} : Finset G) + H
  have hi : V ∩ (U + J) ⊆ (U ∩ V) + J := by
    intro z hz
    obtain ⟨hv, hu⟩ := mem_inter.mp hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hu
    refine mem_add.mpr ⟨x, mem_inter.mpr ⟨hx, in_coset.mpr ?_⟩, y, hy, rfl⟩
    convert hH _ (in_coset.mp hv) _ hy using 1
    abel
  have ht : V ∪ (U + J) ⊆ U + H :=
    union_subset (add_subset_add_right (singleton_subset_iff.mpr ha)) (add_subset_add_left hj)
  have he := card_union_add_card_inter V (U + J)
  rw [show #V = #H from card_singleton_add ..] at he
  exact he ▸ Nat.add_le_add (card_le_card ht) (card_le_card hi)

lemma Minimal.piece (hm : Minimal R U k C P)
    (ih : ∀ X Y : Finset G, X.Nonempty → Y.Nonempty → #(X + Y) < #R → Bound X Y)
    (hC : C.Nonempty) (hA : A.Nonempty) (hB : B.Nonempty)
    (hsub : A + B ⊆ R) (hf : A + B ⊆ {a} + period P)
    (hmiss : ¬ ({a} : Finset G) + period P ⊆ R) :
    let J := period (A+B)
    J ⊆ period P ∧ #A + #B + #J ≤ #(period P) ∧
    #(A + J) + #(B + J) + #(U + period P) < #(period P) + #(U + J) ∧
    #C + #A + #B ≤ #R + #J := by
  let T := A + B
  let J := period T
  obtain ⟨x,hx⟩ := add_nonempty.mpr ⟨hA,hB⟩
  have fill : ∀ z ∈ ({a} : Finset G) + period P, ∀ y ∈ ({a} : Finset G) + period P,
      y - z ∈ period P := by
    intro z hz y hy
    simpa using period_sub (in_coset.mp hy) (in_coset.mp hz)
  have hj : J ⊆ period P := by
    intro t ht
    simpa using fill _ (hf hx) _ (hf (mem_period.mp ht x hx))
  have hn : ¬period P ⊆ J := by
    intro h
    apply hmiss
    intro y hy
    exact hsub (by simpa using mem_period.mp (h (fill _ (hf hx) _ hy)) x hx)
  have hd : Disjoint C T := by
    refine disjoint_left.mpr fun z hz ht => hmiss ?_
    intro y hy
    exact hm.sub (by simpa using mem_period.mp (hm.stable (fill _ (hf ht) _ hy)) z hz)
  have hu : C ∪ T ⊆ R := union_subset hm.sub hsub
  have he := card_union_of_disjoint hd
  have hc := card_le_card hu
  rw [he] at hc
  have hlt : #T < #R := by have := card_pos.mpr hC; omega
  have hk : #(A + J) + #(B + J) ≤ #T + #J := ih A B hA hB hlt
  have bad : #C + #T + #J < #(U + J) + k := by
    by_contra! hh
    apply hn
    apply (eq_of_subset_of_card_le hj _).ge
    apply hm.least (C ∪ T) T
    refine ⟨hu, ?_, by rwa [he]⟩
    intro t ht
    refine mem_period.mpr fun y hy => ?_
    rcases mem_union.mp hy with hy | hy
    · exact mem_union_left _ (mem_period.mp (hm.stable (hj ht)) y hy)
    · exact mem_union_right _ (mem_period.mp ht y hy)
  have lim := hm.size
  have mono := card_le_card (add_subset_add_left (s := U) hj)
  have ha : #A ≤ #(A + J) := card_le_card (extend A (zero_period T))
  have hb : #B ≤ #(B + J) := card_le_card (extend B (zero_period T))
  have gap : #J ≤ #(period P) - (#(A + J) + #(B + J)) :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub
      (period_dvd (S := T) (A := period P) (by
        intro t ht
        exact mem_period.mpr fun _ hy => period_add hy (hj ht)))
      (dvd_add (dvd_thickening A T) (dvd_thickening B T)))
  change J ⊆ period P ∧ #A + #B + #J ≤ #(period P) ∧
    #(A + J) + #(B + J) + #(U + period P) < #(period P) + #(U + J) ∧
    #C + #A + #B ≤ #R + #J
  exact ⟨hj, by omega, by omega, by omega⟩

end IntervalCubes.Kneser
