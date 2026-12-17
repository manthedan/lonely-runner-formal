module

public import EvenCubes.SymmetricGroup

public section

open Equiv Equiv.Perm Multiset

namespace EvenCubes

variable {n x y z : ℕ} {X : Finset ℕ}

/-- A permutation realizing a multiset of positive parts, counting fixed points
as cycles of length one. -/
theorem exists_perm_with_parts (m : Multiset ℕ) (hp : ∀ i ∈ m, 0 < i) (hs : m.sum = n) :
    ∃ σ : Perm (Fin n), σ.partition.parts = m := by
  let t := m.filter (fun i => 2 ≤ i)
  let u := m.filter (fun i => ¬ 2 ≤ i)
  have hm : t + u = m := filter_add_not (fun i => 2 ≤ i) m
  have hu : u = replicate u.card 1 := by
    apply eq_replicate_card.mpr
    intro i hi
    obtain ⟨him, hlt⟩ := mem_filter.mp hi
    have := hp i him
    omega
  have hsum : t.sum + u.card = n := by
    have h := congrArg Multiset.sum hm
    rw [sum_add, hu, sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one, hs] at h
    exact h
  obtain ⟨σ, hσ⟩ := (exists_with_cycleType_iff (Fin n) (m := t)).mpr
    ⟨by rw [Fintype.card_fin]; omega, fun _ h => (mem_filter.mp h).2⟩
  refine ⟨σ, ?_⟩
  rw [parts_partition, ← sum_cycleType, hσ, Fintype.card_fin, show n - t.sum = u.card by omega,
    ← hu, hm]

/-- An invariant subset and its complement split the entire cycle partition. -/
theorem invariant_set_partition (σ : Perm (Fin n)) (S : Finset (Fin n))
    (hS : ∀ i, σ i ∈ S ↔ i ∈ S) :
    ∃ a b : Multiset ℕ, a + b = σ.partition.parts ∧ a.sum = S.card ∧ b.sum = n - S.card := by
  let f : Perm S := σ.subtypePerm hS
  have hSc : ∀ i, σ i ∉ S ↔ i ∉ S := fun i => not_congr (hS i)
  let g : Perm {i // i ∉ S} := σ.subtypePerm hSc
  have hd : (ofSubtype f).Disjoint (ofSubtype g) := by
    intro i
    by_cases hi : i ∈ S
    · exact .inr (ofSubtype_apply_of_not_mem g (not_not.mpr hi))
    · exact .inl (ofSubtype_apply_of_not_mem f hi)
  have he : ofSubtype f * ofSubtype g = σ := by
    apply Perm.ext
    intro i
    rw [Perm.mul_apply]
    by_cases hi : i ∈ S
    · rw [ofSubtype_apply_of_not_mem g (not_not.mpr hi)]
      exact ofSubtype_subtypePerm_of_mem hS hi
    · have hgi : ofSubtype g i = σ i := ofSubtype_subtypePerm_of_mem hSc hi
      rw [hgi, ofSubtype_apply_of_not_mem f ((hSc i).mpr hi)]
  have htype := hd.cycleType_mul
  rw [he, cycleType_ofSubtype, cycleType_ofSubtype] at htype
  have hc : Fintype.card {i // i ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  refine ⟨f.partition.parts, g.partition.parts, ?_,
    f.partition.parts_sum.trans (Fintype.card_coe S), g.partition.parts_sum.trans hc⟩
  have h₁ := f.sum_cycleType_le
  have h₂ := g.sum_cycleType_le
  have h₃ := S.card_le_univ
  rw [Fintype.card_coe] at h₁
  rw [hc] at h₂
  rw [Fintype.card_fin] at h₃
  simp only [parts_partition, ← sum_cycleType, htype, sum_add, Fintype.card_coe,
    Fintype.card_fin, hc]
  rw [add_add_add_comm, ← replicate_add]
  congr 2
  omega

/-- In even degree a permutation with four cycles has positive sign, including
the case where some cycles are fixed points. -/
theorem sign_four_cycles (hn : Even n) (σ : Perm (Fin n)) (hσ : σ.partition.parts.card = 4) :
    σ.sign = 1 := by
  rw [sign_of_cycleType]
  apply Even.neg_one_pow
  rw [parts_partition, card_add, card_replicate, ← sum_cycleType, Fintype.card_fin] at hσ
  rw [Nat.even_iff] at hn ⊢
  have hle := σ.sum_cycleType_le
  rw [Fintype.card_fin] at hle
  omega

private theorem split_cons_le {a b : Multiset ℕ} {k : ℕ} (h : a ≤ k ::ₘ b) :
    a ≤ b ∨ ∃ t ≤ b, a = k ::ₘ t := by
  rw [← mem_powerset, powerset_cons, mem_add, mem_map] at h
  rcases h with h | ⟨t, ht, he⟩
  · exact .inl (mem_powerset.mp h)
  · exact .inr ⟨t, mem_powerset.mp ht, he.symm⟩

/-- The seven possible nonempty subsums are the seven membership tests
in the definition of a cube. -/
private theorem sum_mem_of_le_three (hc : (x, y, z) ∈ cubes n X)
    {a : Multiset ℕ} (ha : a ≤ {x, y, z}) (hp : 0 < a.sum) : a.sum ∈ X := by
  simp only [cubes, Finset.mem_filter, Finset.mem_product] at hc
  obtain ⟨⟨hx, hy, hz⟩, hxy, hxz, hyz, hxyz, _⟩ := hc
  rcases split_cons_le ha with ha | ⟨b, hb, rfl⟩
  · rcases split_cons_le ha with ha | ⟨b, hb, rfl⟩
    · rcases le_singleton.mp ha with rfl | rfl
      · simp at hp
      · simpa using hz
    · rcases le_singleton.mp hb with rfl | rfl
      · simpa using hy
      · simpa using hyz
  · rcases split_cons_le hb with hb | ⟨c, hc, rfl⟩
    · rcases le_singleton.mp hb with rfl | rfl
      · simpa using hx
      · simpa using hxz
    · rcases le_singleton.mp hc with rfl | rfl
      · simpa using hxy
      · simpa [Nat.add_assoc] using hxyz

/-- In any splitting of four parts, one side uses only the first three.
This also holds when some of the parts coincide. -/
private theorem split_four_parts {a b : Multiset ℕ} {w : ℕ} (h : a + b = {x, y, z, w}) :
    a ≤ {x, y, z} ∨ b ≤ {x, y, z} := by
  have he : a + b = w ::ₘ {x, y, z} := by
    rw [h, ← singleton_add, add_comm]
    simp only [insert_eq_cons, cons_add, singleton_add]
  by_cases hw : w ∈ a
  · rw [← cons_erase hw, cons_add, cons_inj_right] at he
    exact .inr ((le_add_left b (a.erase w)).trans_eq he)
  · exact .inl ((le_cons_of_notMem hw).mp ((le_add_right a b).trans_eq he))

/-- Every permutation with the four prescribed parts has its nontrivial invariant
sizes in `X`. If the fourth part occurs in the subset, use the complement. -/
theorem invariantSizesIn_of_cube (hX : Symmetric n X) (hc : (x, y, z) ∈ cubes n X)
    {σ : Perm (Fin n)} (hσ : σ.partition.parts = {x, y, z, n - x - y - z}) :
    InvariantSizesIn σ X := by
  intro S hp hl hS
  obtain ⟨a, b, hsplit, ha, hb⟩ := invariant_set_partition σ S hS
  rcases split_four_parts (hsplit.trans hσ) with h | h
  · rw [← ha]
    exact sum_mem_of_le_three hc h (by omega)
  · have hmem := sum_mem_of_le_three hc h (by omega)
    have hcomp := (hX _ hmem).2.2
    rwa [show n - b.sum = S.card by omega] at hcomp

/-- A cube produces an even permutation with the four specified cycle lengths.
The partition includes fixed points, so no hypothesis excluding parts of size
one is needed. -/
theorem exists_four_cycles (hn : Even n) (hX : Symmetric n X) (hc : (x, y, z) ∈ cubes n X) :
    ∃ σ : Perm (Fin n), σ.partition.parts = {x, y, z, n - x - y - z} ∧
      σ.sign = 1 ∧ InvariantSizesIn σ X := by
  have hmem := hc
  simp only [cubes, Finset.mem_filter, Finset.mem_product] at hmem
  obtain ⟨⟨hx, hy, hz⟩, _, _, _, hxyz, _⟩ := hmem
  have hlt := (hX _ hxyz).2.1
  let m : Multiset ℕ := {x, y, z, n - x - y - z}
  have hp : ∀ i ∈ m, 0 < i := by
    intro i hi
    simp only [m, insert_eq_cons, mem_cons, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact (hX _ hx).1
    · exact (hX _ hy).1
    · exact (hX _ hz).1
    · omega
  have hs : m.sum = n := by
    simp only [m, insert_eq_cons, sum_cons, sum_singleton]
    omega
  obtain ⟨σ, hσ⟩ := exists_perm_with_parts m hp hs
  refine ⟨σ, hσ, sign_four_cycles hn σ ?_, invariantSizesIn_of_cube hX hc hσ⟩
  simp [hσ, m]

end EvenCubes
