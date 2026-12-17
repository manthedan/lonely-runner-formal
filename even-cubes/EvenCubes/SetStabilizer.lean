module

public import EvenCubes.EvenConjugators

/-! A single proper subgroup per subsum, uniformly over all cycle partitions. -/

public section
open Equiv Equiv.Perm Multiset
namespace EvenCubes

variable {n k : ℕ}

private def preserving (S : Finset (Fin n)) : Subgroup (Perm (Fin n)) where
  carrier := {σ | ∀ i, σ i ∈ S ↔ i ∈ S}
  one_mem' _ := Iff.rfl
  mul_mem' ha hb i := (ha _).trans (hb i)
  inv_mem' := by
    intro σ h i
    simpa using (h (σ⁻¹ i)).symm

private lemma realize (α : Type) [Fintype α] [DecidableEq α] {a : Multiset ℕ}
    (h : a.sum = Fintype.card α) :
    ∃ σ : Perm α, σ.cycleType = a.filter (2 ≤ ·) := by
  apply (exists_with_cycleType_iff _).mpr
  refine ⟨?_,fun _ hx => (mem_filter.mp hx).2⟩
  obtain ⟨b,hb⟩ := Multiset.le_iff_exists_add.mp (filter_le (2 ≤ ·) a)
  exact (Nat.le_add_right _ b.sum).trans_eq (by rw [← sum_add, ← hb,h])

private theorem set_group_perm (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n) :
    ∃ H : Subgroup (Perm (Fin n)), H ≠ ⊤ ∧ ¬ H ≤ alternatingGroup (Fin n) ∧
      ∀ σ : Perm (Fin n), ∀ a ≤ σ.partition.parts, a.sum = k →
        ∃ g : Perm (Fin n), g * σ * g⁻¹ ∈ H := by
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset (Fin n)).card by simpa using hkn.le)
  refine ⟨preserving S,?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (hS.symm ▸ hk : 0 < S.card)
    obtain ⟨y,_,hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show S.card < (Finset.univ : Finset (Fin n)).card by simpa [hS] using hkn)
    intro he
    have ht : swap x y ∈ preserving S := he.symm ▸ Subgroup.mem_top _
    exact hy (by simpa using (show swap x y x ∈ S ↔ x ∈ S from ht x).mpr hx)
  · intro h
    have aux (x y : Fin n) (hxy : x ≠ y) (hS : x ∈ S ↔ y ∈ S) : False := by
      have ht : swap x y ∈ preserving S := by
        intro i
        by_cases hix : i = x
        · rw [hix, swap_apply_left]
          exact hS.symm
        by_cases hiy : i = y
        · rw [hiy, swap_apply_right]
          exact hS
        rw [swap_apply_of_ne_of_ne hix hiy]
      have hsign := h ht
      rw [mem_alternatingGroup, sign_swap hxy] at hsign
      exact absurd hsign (by decide)
    by_cases hbig : 1 < S.card
    · obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hbig
      exact aux x y hxy (iff_of_true hx hy)
    have hc : 1 < Sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hc
    exact aux x y hxy (iff_of_false (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy))
  intro σ a ha hsum
  obtain ⟨b,hb⟩ := Multiset.le_iff_exists_add.mp ha
  obtain ⟨f,hf⟩ := realize S (a := a) (by rw [Fintype.card_coe,hS,hsum])
  obtain ⟨g,hg⟩ := realize {i // i ∉ S} (a := b) (by
    have h := σ.partition.parts_sum
    rw [hb,sum_add,hsum,Fintype.card_fin] at h
    rw [Fintype.card_subtype_compl,Fintype.card_coe,hS,Fintype.card_fin]
    omega)
  have hd : (ofSubtype f).Disjoint (ofSubtype g) := by
    intro i
    by_cases hi : i ∈ S
    · exact .inr (ofSubtype_apply_of_not_mem g (not_not.mpr hi))
    · exact .inl (ofSubtype_apply_of_not_mem f hi)
  have hc : IsConj σ (ofSubtype f * ofSubtype g) := by
    rw [isConj_iff_cycleType_eq, hd.cycleType_mul, cycleType_ofSubtype,
      cycleType_ofSubtype,hf,hg,← filter_add,← hb,filter_parts_partition_eq_cycleType]
  obtain ⟨u,hu⟩ := isConj_iff.mp hc
  refine ⟨u,?_⟩
  rw [hu]
  intro i
  rw [Perm.mul_apply]
  by_cases hi : i ∈ S
  · rw [ofSubtype_apply_of_not_mem g (not_not.mpr hi),ofSubtype_apply_of_mem f hi]
    exact iff_of_true (f ⟨i,hi⟩).property hi
  · have hgi : ofSubtype g i ∉ S := by
      rw [ofSubtype_apply_of_mem g hi]
      exact (g ⟨i,hi⟩).property
    rw [ofSubtype_apply_of_not_mem f hgi]
    exact iff_of_false hgi hi

/-- One subgroup suffices even for cycle types that split into two
conjugacy classes in the alternating group. -/
theorem set_group (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n) :
    ∃ H : Subgroup (alternatingGroup (Fin n)), H ≠ ⊤ ∧
      ∀ σ : alternatingGroup (Fin n), ∀ a ≤ σ.val.partition.parts, a.sum = k →
        ∃ g : alternatingGroup (Fin n), g * σ * g⁻¹ ∈ H := by
  obtain ⟨H,hH,ht,h⟩ := set_group_perm hn hk hkn
  obtain ⟨K,hK,h'⟩ := restrict_cover hH ht
  exact ⟨K,hK, fun σ a ha hs => h' σ (h σ.val a ha hs)⟩

end EvenCubes
