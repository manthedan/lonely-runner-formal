module

public import UniformCount.Marks
public import UniformCount.Lower

/-! Disjoint zero sums, compression, and the mark obstruction (Groups §1). -/

@[expose] public section
namespace UniformCount
open Finset

variable {I J G H V : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup V]
  {m l q : ℕ}

/-- A family of disjoint nonempty zero sums, all supported in S. -/
def Packs (a : I → G) (S : Finset I) (l : ℕ) : Prop :=
  ∃ B : Fin l → Finset I, Pairwise (Function.onFun Disjoint B) ∧
    ∀ i, B i ⊆ S ∧ (B i).Nonempty ∧ ∑ x ∈ B i, a x = 0

theorem Packs.single {a : I → G} {S : Finset I}
    (h : ∃ t ⊆ S, t.Nonempty ∧ ∑ x ∈ t, a x = 0) : Packs a S 1 := by
  obtain ⟨t, ht⟩ := h
  exact ⟨fun _ => t, fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ => ht⟩

theorem Packs.cons [DecidableEq I] {a : I → G} {S t : Finset I}
    (ht : t ⊆ S) (hne : t.Nonempty) (hz : ∑ x ∈ t, a x = 0)
    (h : Packs a (S \ t) l) : Packs a S (l+1) := by
  obtain ⟨B, hd, hb⟩ := h
  have dis (i) : Disjoint t (B i) := disjoint_sdiff.mono_right (hb i).1
  refine ⟨Fin.cons t B, ?_, ?_⟩
  · intro i j hij
    change Disjoint (Fin.cons (α := fun _ => Finset I) t B i)
      (Fin.cons (α := fun _ => Finset I) t B j)
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact (hij rfl).elim
    · exact dis _
    · exact (dis _).symm
    · exact hd (fun e => hij (congrArg Fin.succ e))
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨ht, hne, hz⟩
    | succ i => exact ⟨(hb i).1.trans sdiff_subset, (hb i).2⟩

theorem Packs.of_map {S : Finset I} {a : I → G} {b : I → H}
    (h : Packs b S l) (hf : ∀ t ⊆ S, ∑ i ∈ t, b i = 0 → ∑ i ∈ t, a i = 0) :
    Packs a S l := by
  obtain ⟨B, hd, hb⟩ := h
  exact ⟨B, hd, fun i => ⟨(hb i).1, (hb i).2.1, hf _ (hb i).1 (hb i).2.2⟩⟩

/-- Replace each selected index by its packet. -/
theorem Packs.expand {S : Finset I} {T : Finset J} {a : I → G} {b : J → H}
    (h : Packs b T l) (E : J → Finset I) (hd : (T : Set J).PairwiseDisjoint E)
    (he : ∀ j ∈ T, E j ⊆ S ∧ (E j).Nonempty) (f : H →+ G)
    (hf : ∀ j ∈ T, ∑ i ∈ E j, a i = f (b j)) : Packs a S l := by
  classical
  obtain ⟨B, hB, hb⟩ := h
  refine ⟨fun i => (B i).biUnion E, ?_, ?_⟩
  · intro i j hij
    refine (disjoint_biUnion_left _ _ _).mpr fun x hx =>
      (disjoint_biUnion_right _ _ _).mpr fun y hy => hd ((hb i).1 hx) ((hb j).1 hy) ?_
    rintro rfl
    exact disjoint_left.mp (hB hij) hx hy
  · intro i
    obtain ⟨ht, hn, hz⟩ := hb i
    refine ⟨biUnion_subset.mpr fun j hj => (he j (ht hj)).1,
      hn.biUnion (fun j hj => (he j (ht hj)).2), ?_⟩
    rw [sum_biUnion (Set.Pairwise.mono (coe_subset.mpr ht) hd),
      sum_congr rfl (fun j hj => hf j (ht hj)), ← map_sum, hz, map_zero]

/-- In the absence of a genuine zero, even the empty partial sum is distinct.
This version allows a local set of marks, e.g. a subgroup intersection. -/
theorem Packs.marks {a : I → G} {S : Finset I} {ι : ZMod q →+ G} {π : G →+ V}
    (h : Packs (π ∘ a) S l) (he : π.ker = ι.range) (A : Finset (ZMod q))
    (h0 : 0 ∉ A) (ha : ∀ t ⊆ S, t.Nonempty → ∀ c, ∑ i ∈ t, a i = ι c → c ∈ A) :
    l ≤ A.card := by
  classical
  obtain ⟨B, hd, hb⟩ := h
  let b (i : Fin l) := ∑ x ∈ B i, a x
  have mark (t : Finset (Fin l)) (ht : t.Nonempty) :
      ∃ c ∈ A, ∑ i ∈ t, b i = ι c := by
    have hπ : π (∑ i ∈ t, b i) = 0 := by
      rw [map_sum]
      apply sum_eq_zero
      intro i _
      unfold b
      rw [map_sum]
      exact (hb i).2.2
    rw [← AddMonoidHom.mem_ker, he] at hπ
    obtain ⟨c, hc⟩ := hπ
    refine ⟨c, ha (t.biUnion B) (biUnion_subset.mpr fun i _ => (hb i).1)
      (ht.biUnion fun i _ => (hb i).2.1) c ?_, hc.symm⟩
    rw [sum_biUnion (show (t : Set (Fin l)).PairwiseDisjoint B from fun _ _ _ _ hij => hd hij)]
    exact hc.symm
  obtain ⟨C, hC, hsum⟩ := prefixes b univ (by
    intro t _ ht hz
    have hsub : t.biUnion B ⊆ S := biUnion_subset.mpr fun i _ => (hb i).1
    apply h0 (ha _ hsub (ht.biUnion fun i _ => (hb i).2.1) 0 ?_)
    rw [sum_biUnion (show (t : Set (Fin l)).PairwiseDisjoint B from fun _ _ _ _ hij => hd hij),
      map_zero]
    exact hz)
  have hsub : C ⊆ insert 0 (A.image ι) := by
    intro g hg
    obtain ⟨t, _, rfl⟩ := hsum g hg
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    obtain ⟨c, hc, heq⟩ := mark t ht
    exact mem_insert_of_mem (mem_image.mpr ⟨c, hc, heq.symm⟩)
  rw [card_univ, Fintype.card_fin] at hC
  have := (card_le_card hsub).trans (card_insert_le _ _)
  have : (A.image ι).card ≤ A.card := card_image_le
  omega

end UniformCount
