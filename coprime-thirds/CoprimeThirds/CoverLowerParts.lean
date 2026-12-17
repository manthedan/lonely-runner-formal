module

public import CoprimeThirds.Definitions

/-! # Realizing partitions and splitting over invariant subsets

Fixed points count as parts of size one. In odd degree, every partition
with an odd number of parts gives a permutation in the alternating
group. Its conjugates have the same partition.
-/

@[expose] public section
namespace CoprimeThirds.CoverLower
open Equiv Equiv.Perm Multiset

variable {n : ℕ}

private lemma recover (s : Multiset ℕ) (hp : ∀ i ∈ s, 0 < i) :
    s = s.filter (2 ≤ ·) + replicate (s.sum - (s.filter (2 ≤ ·)).sum) 1 := by
  let t := s.filter (fun i => ¬ 2 ≤ i)
  have he : s.filter (2 ≤ ·) + t = s := filter_add_not _ _
  have ht : t = replicate t.card 1 := by
    apply eq_replicate_card.mpr
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    have := hp i hi
    omega
  have hsum := congrArg Multiset.sum he
  rw [sum_add,ht,sum_replicate,nsmul_eq_mul,Nat.cast_id,mul_one] at hsum
  rw [show s.sum - (s.filter (2 ≤ ·)).sum = t.card by omega, ← ht]
  exact he.symm

/-- Realize the complete cycle partition, including any singleton parts. -/
lemma realize (ho : Odd n) {s : Multiset ℕ} (hs : s.sum = n) (hp : ∀ i ∈ s, 0 < i)
    (hc : Odd s.card) : ∃ σ : alternatingGroup (Fin n), (σ : Perm (Fin n)).partition.parts = s := by
  have hle : (s.filter (2 ≤ ·)).sum ≤ Fintype.card (Fin n) := by
    obtain ⟨t,ht⟩ := Multiset.le_iff_exists_add.mp (filter_le (2 ≤ ·) s)
    exact (Nat.le_add_right _ t.sum).trans_eq (by rw [← sum_add,← ht,hs,Fintype.card_fin])
  obtain ⟨σ,hσ⟩ := (exists_with_cycleType_iff (Fin n)).mpr
    ⟨hle,fun _ hi => (mem_filter.mp hi).2⟩
  have he : σ.partition.parts = s := by
    rw [parts_partition,← sum_cycleType,hσ,Fintype.card_fin,← hs]
    exact (recover s hp).symm
  refine ⟨⟨σ,?_⟩,he⟩
  rw [mem_alternatingGroup,sign_of_cycleType]
  apply Even.neg_one_pow
  rw [← he,parts_partition,card_add,card_replicate,← sum_cycleType,Fintype.card_fin] at hc
  have hs' := σ.sum_cycleType_le
  rw [Fintype.card_fin] at hs'
  rw [Nat.odd_iff] at ho hc
  rw [Nat.even_iff]
  omega

/-- Pass from subgroups of the alternating group to permutation groups. -/
def ambient (H : Subgroup (alternatingGroup (Fin n))) : Subgroup (Perm (Fin n)) :=
  H.map (alternatingGroup (Fin n)).subtype

lemma proper {H : Subgroup (alternatingGroup (Fin n))} (hne : H ≠ ⊤) :
    ¬ alternatingGroup (Fin n) ≤ ambient H := by
  intro h
  apply hne
  apply (Subgroup.eq_top_iff' _).mpr
  intro x
  have hx : (x : Perm (Fin n)) ∈ ambient H := h x.property
  obtain ⟨y,hy,he⟩ := hx
  exact (Subgroup.subtype_injective _ he) ▸ hy

lemma covered {C : Finset (Subgroup (alternatingGroup (Fin n)))} (ho : Odd n)
    (hC : NormalCover C) {s : Multiset ℕ} (hs : s.sum = n) (hp : ∀ i ∈ s, 0 < i)
    (hc : Odd s.card) :
    ∃ H ∈ C, ∃ σ ∈ ambient H, σ.partition.parts = s := by
  obtain ⟨σ,hσ⟩ := realize ho hs hp hc
  obtain ⟨H,hH,g,hg⟩ := hC.2 σ
  let τ : Perm (Fin n) := ↑(g * σ * g⁻¹)
  have he : IsConj (σ : Perm (Fin n)) τ := isConj_iff.mpr ⟨g,rfl⟩
  exact ⟨H,hH,τ,⟨_,hg,rfl⟩,by rw [← partition_eq_of_isConj.mp he,hσ]⟩

/-- An invariant subset and its complement induce a decomposition into
two submultisets whose sums are the two sizes. -/
lemma split_parts {σ : Perm (Fin n)} {S : Finset (Fin n)}
    (h : ∀ x, σ x ∈ S ↔ x ∈ S) :
    ∃ a b : Multiset ℕ, σ.partition.parts = a+b ∧ a.sum = S.card ∧ b.sum = n-S.card := by
  let f := σ.subtypePerm h
  have h' : ∀ x, σ x ∉ S ↔ x ∉ S := fun x => not_congr (h x)
  let g := σ.subtypePerm (p := fun x => x ∉ S) h'
  have hd : (ofSubtype f).Disjoint (ofSubtype g) := by
    intro i
    by_cases hi : i ∈ S
    · exact .inr (ofSubtype_apply_of_not_mem g (not_not.mpr hi))
    · exact .inl (ofSubtype_apply_of_not_mem f hi)
  have he : ofSubtype f * ofSubtype g = σ := by
    apply Equiv.ext
    intro i
    rw [Perm.mul_apply]
    by_cases hi : i ∈ S
    · rw [ofSubtype_apply_of_not_mem g (not_not.mpr hi)]
      exact ofSubtype_subtypePerm_of_mem h hi
    · rw [show ofSubtype g i = σ i from ofSubtype_subtypePerm_of_mem (p := fun x => x ∉ S) h' hi]
      exact ofSubtype_apply_of_not_mem f ((h' i).mpr hi)
  have hsum : f.partition.parts.sum = S.card := by
    rw [f.partition.parts_sum,Fintype.card_coe]
  have hsum' : g.partition.parts.sum = n - S.card := by
    rw [g.partition.parts_sum,Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]
  refine ⟨f.partition.parts,g.partition.parts,?_,hsum,hsum'⟩
  have hs : (f.partition.parts + g.partition.parts).sum = n := by
    rw [sum_add,hsum,hsum',Nat.add_sub_of_le (by simpa using S.card_le_univ)]
  have hp : ∀ i ∈ f.partition.parts + g.partition.parts, 0 < i := by
    intro i hi
    exact (mem_add.mp hi).elim (fun h => f.partition.parts_pos h) (fun h => g.partition.parts_pos h)
  have hc : σ.cycleType = f.cycleType + g.cycleType := by
    rw [← he,hd.cycleType_mul,cycleType_ofSubtype,cycleType_ofSubtype]
  rw [parts_partition,← sum_cycleType,hc,Fintype.card_fin]
  have hr := recover _ hp
  rw [hs,filter_add,filter_parts_partition_eq_cycleType,filter_parts_partition_eq_cycleType] at hr
  exact hr.symm

end CoprimeThirds.CoverLower
