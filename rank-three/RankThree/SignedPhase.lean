module

public import RankThree.FineCells
public import RankThree.SignedAnchor
public import RankThree.FourReserves
public import RankThree.Chunks
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The multiplier is uniformly bounded for a fixed length ratio.
Unwrapping gives exact equations even when the prescribed signed
relations have support larger than p. -/

public section
namespace RankThree
open Finset Module
open scoped Classical

theorem signed_phase (A : ℕ) : ∃ D : ℕ, 1 ≤ D ∧
    ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] {p e : ℕ}
      [Fact p.Prime] [Module (ZMod p) G] [NeZero e],
    (finrank (ZMod p) G = 1 ∨ finrank (ZMod p) G = 2) → p ∣ e →
    ∀ (S : Finset ι) (y : ι → G), (∀ i ∈ S, y i ≠ 0) → p ≤ S.card → S.card ≤ A*p →
    (∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      finrank (ZMod p) G = 2 → p ≤ (S.filter fun i => y i ∉ V).card) →
    ∀ (c : ι → ZMod e) (M : ℕ), ShortRelations p S y c M → 100*D*M ≤ e →
    ∃ n : ℕ, 1 ≤ n ∧ ∃ x : ι → ℤ, (∀ I ⊆ S, 40*|∑ i ∈ I, x i| ≤ (e:ℤ)) ∧
      ∀ I ⊆ S, ∀ J ⊆ S, (∑ i ∈ I, y i) = ∑ i ∈ J, y i →
      ∀ z : ℤ, |z| ≤ M → (z : ZMod e) = (∑ i ∈ I, c i) - ∑ i ∈ J, c i →
      (∑ i ∈ I, x i) - ∑ i ∈ J, x i = n*z := by
  obtain ⟨D,hD,h⟩ := fine_cells (10^60) (100000*(A+1)) (by decide) (by omega)
  refine ⟨D,hD,?_⟩
  intro ι G _ _ _ p e hp _ _ hd hpe S y hy hs ha hout c M hM he
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨R,E,t,hr,hn,hdj,hE,hrep⟩ := four_reserves hd S y hy hs hout
  obtain ⟨B,hB⟩ := signed_anchor hp2 (Int.natCast_nonneg _) hM R E t hr hn hdj hrep
  let U := {I : Finset ι // I ⊆ S ∧ 8*I.card ≤ p+6 ∧ ∃ j, ∀ k, k ≠ j → Disjoint I (R k)}
  have : Nonempty U := ⟨⟨∅, empty_subset _, by simp, 0, by simp⟩⟩
  let u (I : U) := ∑ i ∈ I.val, y i
  let v (I : U) := ∑ i ∈ I.val, c i
  have hex (x : G) : e • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), (ZMod.natCast_eq_zero_iff _ _).mpr hpe, zero_smul]
  have he' : 100*((D:ℤ)*M) ≤ e := by
    rw [← mul_assoc]
    exact_mod_cast he
  obtain ⟨n,h1,h2,χ,hχ⟩ := h hex E hE B u v (by
    intro I J a ha b hb d hd g hg heq
    obtain ⟨z,hz,ez⟩ := hB _ I.property.1 I.property.2.1 I.property.2.2
      _ J.property.1 J.property.2.1 J.property.2.2 a ha b hb d hd g hg heq
    refine ⟨z, (mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg D)).trans ?_,ez⟩
    rw [mul_left_comm]
    have : 0 ≤ (D:ℤ)*M := by positivity
    omega)
  let w := fun i => n • c i + χ (y i)
  obtain ⟨x,hx,hb⟩ := unwrap_four hp2 (NeZero.pos e) S ha R hdj w (by
    intro I hi hc hI
    obtain ⟨z,hz,ez⟩ := hχ ⟨I,hi,hc,hI⟩
    refine ⟨z,hz,?_⟩
    unfold w
    rw [sum_add_distrib, ← map_sum, sum_nsmul]
    exact ez)
  have ex (I : Finset ι) (hi : I ⊆ S) :
      ((∑ i ∈ I, x i : ℤ) : ZMod e) = n • (∑ i ∈ I, c i) + χ (∑ i ∈ I, y i) := by
    rw [Int.cast_sum, sum_congr rfl (fun i h => hx i (hi h))]
    unfold w
    rw [sum_add_distrib, ← map_sum, sum_nsmul]
  refine ⟨n,h1,x,hb,?_⟩
  intro I hi J hj hIJ z hz ez
  have hepos := NeZero.pos e
  apply small_unique (M := (e:ℤ)/4) (e := e) (by omega)
  · have := hb I hi
    have := hb J hj
    exact (abs_sub _ _).trans (by omega)
  · rw [abs_mul, Nat.abs_cast]
    have hh := mul_le_mul (show (n:ℤ) ≤ D by exact_mod_cast h2) hz
      (abs_nonneg z) (Int.natCast_nonneg _)
    omega
  · rw [Int.cast_sub, ex I hi, ex J hj, hIJ, add_sub_add_right_eq_sub,
      Int.cast_mul, Int.cast_natCast, ez, ← nsmul_eq_mul, smul_sub]

end RankThree
