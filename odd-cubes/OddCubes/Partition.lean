module

public import OddCubes.FourCycles

/-! # Cycle partitions at odd multiples of three

A negative permutation has an even number of cycles, counting fixed points.
If there are at least four cycles then among the first three lengths there
is a nonempty subsum divisible by three. The complement may be smaller.
-/

public section

open Equiv Equiv.Perm Multiset

namespace OddCubes

/-- A run of one, two or three successive terms has sum zero modulo three. -/
private theorem three_parts {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ s ≤ ({a, b, c} : Multiset ℕ), 0 < s.sum ∧ 3 ∣ s.sum := by
  have h : 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c ∨ 3 ∣ (a + b) ∨ 3 ∣ (b + c) ∨ 3 ∣ (a + (b + c)) := by
    omega
  rcases h with h|h|h|h|h|h
  · exact ⟨{a}, singleton_le.mpr (by simp), by simpa, by simpa⟩
  · exact ⟨{b}, singleton_le.mpr (by simp), by simpa, by simpa⟩
  · exact ⟨{c}, singleton_le.mpr (by simp), by simpa, by simpa⟩
  · refine ⟨{a, b}, cons_le_cons a (singleton_le.mpr (by simp)), ?_, ?_⟩
    · simp only [insert_eq_cons, sum_cons, sum_singleton]
      omega
    · simpa
  · refine ⟨{b, c}, le_cons_self _ _, ?_, ?_⟩
    · simp only [insert_eq_cons, sum_cons, sum_singleton]
      omega
    · simpa
  · refine ⟨_, le_rfl, ?_, ?_⟩
    · simp only [insert_eq_cons, sum_cons, sum_singleton]
      omega
    · simpa

/-- A nonempty proper subsum divisible by three gives one at most half
the total when the total is divisible by three. -/
private theorem small_side {m s : Multiset ℕ} {n : ℕ} (hm : m.sum = n) (h3 : 3 ∣ n)
    (hs : s ≤ m) (hp : 0 < s.sum) (hl : s.sum < n) (hd : 3 ∣ s.sum) :
    ∃ t ≤ m, 0 < t.sum ∧ 2 * t.sum ≤ n ∧ 3 ∣ t.sum := by
  by_cases h : 2 * s.sum ≤ n
  · exact ⟨s, hs, hp, h, hd⟩
  obtain ⟨t, he⟩ := Multiset.le_iff_exists_add.mp hs
  rw [he, sum_add] at hm
  exact ⟨t, (Multiset.le_add_left t s).trans_eq he.symm, by omega, by omega, by omega⟩

/-- The subsum bound allows repeated lengths and cycles of length one. -/
theorem partition_subsum {m : Multiset ℕ} {n : ℕ} (hm : m.sum = n) (h3 : 3 ∣ n)
    (hp : ∀ i ∈ m, 0 < i) (hc : 4 ≤ m.card) :
    ∃ s ≤ m, 0 < s.sum ∧ 2 * s.sum ≤ n ∧ 3 ∣ s.sum := by
  obtain ⟨a, ha⟩ := card_pos_iff_exists_mem.mp (show 0 < m.card by omega)
  obtain ⟨m₁, rfl⟩ := exists_cons_of_mem ha
  rw [card_cons] at hc
  obtain ⟨b, hb⟩ := card_pos_iff_exists_mem.mp (show 0 < m₁.card by omega)
  obtain ⟨m₂, rfl⟩ := exists_cons_of_mem hb
  rw [card_cons] at hc
  obtain ⟨c, hc'⟩ := card_pos_iff_exists_mem.mp (show 0 < m₂.card by omega)
  obtain ⟨t, rfl⟩ := exists_cons_of_mem hc'
  rw [card_cons] at hc
  obtain ⟨d, hd⟩ := card_pos_iff_exists_mem.mp (show 0 < t.card by omega)
  have ht : 0 < t.sum := by
    have hd' := hp d (by simp [hd])
    exact Nat.pos_of_ne_zero fun he => hd'.ne' (sum_eq_zero_iff.mp he d hd)
  obtain ⟨s, hs, hsp, hsd⟩ :=
    three_parts (hp a (by simp)) (hp b (by simp)) (hp c (by simp))
  have he : a ::ₘ b ::ₘ c ::ₘ t = ({a, b, c} : Multiset ℕ) + t := by
    simp only [insert_eq_cons, cons_add, singleton_add]
  rw [he, sum_add] at hm
  rw [he]
  refine small_side (by rw [sum_add, hm]) h3 (hs.trans (Multiset.le_add_right _ _)) hsp ?_ hsd
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hs
  rw [hu, sum_add] at hm
  omega

/-- The three possibilities used to construct a cover at degrees divisible by three. -/
theorem partition_cases {n : ℕ} (hn : Odd n) (h3 : 3 ∣ n) (σ : Equiv.Perm (Fin n)) :
    σ.sign = 1 ∨
      (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ σ.partition.parts = {a, b}) ∨
      (∃ s ≤ σ.partition.parts, 0 < s.sum ∧ 2 * s.sum ≤ n ∧ 3 ∣ s.sum) := by
  have hs : σ.partition.parts.sum = n := σ.partition.parts_sum.trans (Fintype.card_fin _)
  by_cases hσ : σ.sign = 1
  · exact .inl hσ
  right
  have hc : 0 < σ.partition.parts.card := by
    by_contra! h
    rw [Multiset.card_eq_zero.mp (by omega : σ.partition.parts.card = 0), sum_zero] at hs
    rw [Nat.odd_iff] at hn
    omega
  by_cases htwo : σ.partition.parts.card = 2
  · left
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp htwo
    rw [hab, insert_eq_cons, sum_cons, sum_singleton] at hs
    exact ⟨a, b, σ.partition.parts_pos (by simp [hab]), σ.partition.parts_pos (by simp [hab]),
      hs, hab⟩
  right
  apply partition_subsum hs h3 (fun _ => σ.partition.parts_pos)
  by_contra! hlt
  apply hσ
  rw [sign_of_cycleType]
  apply Even.neg_one_pow
  have hle := σ.sum_cycleType_le
  rw [Fintype.card_fin] at hle
  rw [parts_partition, card_add, card_replicate, ← sum_cycleType, Fintype.card_fin] at hlt hc htwo
  rw [Nat.odd_iff] at hn
  rw [Nat.even_iff]
  omega

end OddCubes
