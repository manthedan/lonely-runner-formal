module

public import EvenCubes.Definitions

public section

namespace EvenCubes

open Finset

/-- The nonzero residue classes modulo three give equality at the density threshold. -/
theorem sharp_example (n : ℕ) (hn : 0 < n) (h3 : 3 ∣ n) :
    ∃ A : Finset ℕ, Symmetric n A ∧ 3 * A.card = 2 * n ∧ cubes n A = ∅ := by
  obtain ⟨k, rfl⟩ := h3
  let A := (range (3 * k)).filter fun x => x % 3 ≠ 0
  have memA (x : ℕ) : x ∈ A ↔ x < 3 * k ∧ x % 3 ≠ 0 := by
    simp only [A, mem_filter, mem_range]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hlt, hmod⟩ := (memA x).mp hx
    refine ⟨by omega, hlt, (memA _).mpr ?_⟩
    omega
  · -- The complementary residue class consists of 0, 3, ..., 3(k - 1).
    have multiples : ((range (3 * k)).filter fun x => x % 3 = 0) =
        (range k).image (fun i => 3 * i) := by
      ext x
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · intro hx
        exact ⟨x / 3, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    have hcard := card_filter_add_card_filter_not (s := range (3 * k)) (fun x => x % 3 = 0)
    rw [multiples, card_image_of_injective _ (by intro i j hij; dsimp at hij; omega), card_range,
      card_range] at hcard
    change k + A.card = 3 * k at hcard
    omega
  · apply eq_empty_of_forall_notMem
    rintro ⟨x, y, z⟩ h
    simp only [cubes, mem_filter, mem_product, memA] at h
    obtain ⟨⟨⟨_, hx⟩, ⟨_, hy⟩, _, hz⟩, ⟨_, hxy⟩, ⟨_, hxz⟩, _, ⟨_, hxyz⟩, _⟩ := h
    -- The pair sums force equal residues, so the total is divisible by three.
    have same (a : ℕ) (ha : a % 3 ≠ 0) (hs : (x + a) % 3 ≠ 0) : a % 3 = x % 3 := by
      by_contra hne
      have sum : x % 3 + a % 3 = 3 := by omega
      apply hs
      rw [Nat.add_mod, sum]
    apply hxyz
    rw [Nat.add_mod, Nat.add_mod x y, same y hy hxy, same z hz hxz]
    have cases : x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases cases with h | h <;> rw [h]

end EvenCubes
