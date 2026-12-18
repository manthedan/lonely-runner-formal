module

public import UniformCount.Spread
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring

/-! Alon–Dubiner, Theorem 1.1 for primes in dimension at most three.
A large affine fiber lets us descend one dimension by translation.
The constants here are deliberately loose. -/

@[expose] public section
namespace UniformCount
open Finset Module
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]

def adBound (d : ℕ) : ℕ := 10^54 * (10^20)^d

private theorem bound_min (d : ℕ) : 10^54 ≤ adBound d :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

omit [DecidableEq ι] in
private theorem repeated_zero {G : Type} [AddCommGroup G] [Fintype G]
    [Module (ZMod p) G] (a : ι → G) (S : Finset ι)
    (h : Fintype.card G * p ≤ S.card) : ∃ t ⊆ S, t.card = p ∧ ∑ i ∈ t, a i = 0 := by
  classical
  obtain ⟨b, _, hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := S) (t := univ) (f := a) (fun _ _ => mem_univ _) univ_nonempty (by simpa using h)
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq hb
  refine ⟨t, ht.trans (filter_subset _ _), hc, ?_⟩
  rw [sum_congr rfl (g := fun _ => b) (fun i hi => (mem_filter.mp (ht hi)).2),
    sum_const, hc, ← Nat.cast_smul_eq_nsmul (ZMod p), CharP.cast_eq_zero, zero_smul]

theorem alonDubiner_finrank (d : ℕ) (hd : d ≤ 3)
    {G : Type} [AddCommGroup G] [Fintype G] [Module (ZMod p) G]
    (hdim : finrank (ZMod p) G ≤ d) (a : ι → G) (S : Finset ι)
    (hs : adBound d * p ≤ S.card) : ∃ t ⊆ S, t.card = p ∧ ∑ i ∈ t, a i = 0 := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction d generalizing G S with
  | zero =>
    apply repeated_zero (p := p)
    rw [Module.card_eq_pow_finrank (K := ZMod p), Nat.eq_zero_of_le_zero hdim, pow_zero]
    exact (Nat.mul_le_mul_right _ (show 1 ≤ adBound 0 by decide)).trans hs
  | succ d ih =>
    by_cases hp' : p < 10^18
    · apply repeated_zero (p := p)
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
      apply le_trans _ hs
      apply Nat.mul_le_mul_right
      exact (Nat.pow_le_pow_left hp'.le _).trans
        ((Nat.pow_le_pow_right (by decide : 0 < 10^18) (hdim.trans hd)).trans
          (le_trans (by decide : (10^18)^3 ≤ 10^54) (bound_min _)))
    have he : adBound (d+1) * p = 10^20 * (adBound d * p) := by
      unfold adBound
      rw [pow_succ]
      ring
    rw [he] at hs
    by_cases h : ∀ f : G →ₗ[ZMod p] ZMod p, f ≠ 0 → ∀ b,
        10^20 * (S.filter fun i => f (a i) = b).card ≤ S.card
    · exact spread_zero (by omega) (hdim.trans hd) a S
        ((Nat.mul_le_mul_right _ (show 4 ≤ adBound (d+1) by
          have := bound_min (d+1); omega)).trans (he.le.trans hs)) h
    push Not at h
    obtain ⟨f, hf, b, hb⟩ := h
    let U := S.filter fun i => f (a i) = b
    have hu : adBound d * p < U.card := Nat.lt_of_mul_lt_mul_left (hs.trans_lt hb)
    obtain ⟨j, hj⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hu)
    let g : ι → f.ker := fun i => if hi : i ∈ U then
      ⟨a i - a j, by
        rw [LinearMap.mem_ker, map_sub, (mem_filter.mp hi).2, (mem_filter.mp hj).2, sub_self]⟩
      else 0
    have hlt := Submodule.finrank_lt (show f.ker ≠ ⊤ from mt LinearMap.ker_eq_top.mp hf)
    obtain ⟨t, ht, hc, hz⟩ := ih (by omega) (G := f.ker) (by omega) g U hu.le
    refine ⟨t, ht.trans (filter_subset _ _), hc, ?_⟩
    have h' := congrArg f.ker.subtype hz
    rw [map_sum, map_zero] at h'
    have hg (i : ι) (hi : i ∈ t) : f.ker.subtype (g i) = a i - a j := by
      simp [g, ht hi]
    rw [sum_congr rfl hg, sum_sub_distrib, sum_const, hc, ← Nat.cast_smul_eq_nsmul (ZMod p),
      CharP.cast_eq_zero, zero_smul, sub_zero] at h'
    exact h'

theorem alonDubiner (a : ι → ZMod p × ZMod p × ZMod p) (S : Finset ι)
    (hs : adBound 3 * p ≤ S.card) : ∃ t ⊆ S, t.card = p ∧ ∑ i ∈ t, a i = 0 :=
  alonDubiner_finrank (p := p) 3 le_rfl (by simp [finrank_prod]) a S hs

end UniformCount
