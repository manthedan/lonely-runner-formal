module

public import RankThree.LineHom

/-! Restriction on the number of fibers admitting a two-digit lift. The
constant fibers force a homomorphism, whose image is killed by p. -/

public section
namespace RankThree
open Finset

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]

/-- A nontrivial reduction modulo p forces at most 2p−1−h constant fibers
when the line has h positions. The empty subset fixes the zero fiber. -/
theorem fiber_bound (S : Finset ι) (T : Finset (ZMod p)) (a : ι → ZMod p)
    (g : ι → ZMod (p^2)) (ha : ∀ i ∈ S, a i ≠ 0) (hs : p+1 ≤ S.card)
    (ht : 0 ∈ T)
    (hg : ∃ i ∈ S, ZMod.castHom (show p ∣ p^2 by rw [pow_two]; exact dvd_mul_right _ _)
      (ZMod p) (g i) ≠ 0)
    (h : ∀ I ⊆ S, ∀ J ⊆ S, (∑ i ∈ I, a i) ∈ T →
      (∑ i ∈ I, a i) = ∑ i ∈ J, a i → (∑ i ∈ I, g i) = ∑ i ∈ J, g i) :
    T.card ≤ 2*p-1-S.card := by
  by_contra! hlt
  have hsize : 2*p ≤ S.card + T.card := by omega
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨χ, hχ⟩ := fiber_hom S T a g ha hs hsize ht h
  obtain ⟨i, hi, hne⟩ := hg
  have hz : p • a i = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hkill : p • g i = 0 := by rw [hχ i hi, ← map_nsmul, hz, map_zero]
  rw [← ZMod.natCast_zmod_val (g i), nsmul_eq_mul, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at hkill
  rw (occs := .pos [1]) [pow_two] at hkill
  apply hne
  rw [← ZMod.natCast_zmod_val (g i), map_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left hp hkill

end RankThree
