module

public import RankThree.SignedPhase
public import RankThree.Rescale
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-! Bounded modular lifting in dimensions one and two. One rational
solution works for all the prescribed signed equations simultaneously.
The length and discrepancy parameters may be taken integral by rounding
the length ratio up and the discrepancy bound down. -/

public section
namespace RankThree
open Finset Module
open scoped Classical

/-- The same constant bounds the modulus ratio required and the height
of every subset sum relative to the discrepancy. No divisibility condition
on e is needed. -/
theorem bounded_lifting (A : ℕ) : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] {p e : ℕ}
      [Fact p.Prime] [Module (ZMod p) G],
    (finrank (ZMod p) G = 1 ∨ finrank (ZMod p) G = 2) →
    ∀ (S : Finset ι) (y : ι → G), (∀ i ∈ S, y i ≠ 0) → p ≤ S.card → S.card ≤ A*p →
    (∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      finrank (ZMod p) G = 2 → p ≤ (S.filter fun i => y i ∉ V).card) →
    ∀ (c : ι → ZMod e) (M : ℕ), ShortRelations p S y c M → C*M ≤ e →
    ∃ x : ι → ℚ, (∀ I ⊆ S, |∑ i ∈ I, x i| ≤ ((C*M : ℕ) : ℚ)) ∧
      ∀ I ⊆ S, ∀ J ⊆ S, (∑ i ∈ I, y i) = ∑ i ∈ J, y i →
      ∀ z : ℤ, |z| ≤ M → (z : ZMod e) = (∑ i ∈ I, c i) - ∑ i ∈ J, c i →
      (∑ i ∈ I, x i) - ∑ i ∈ J, x i = (z : ℚ) := by
  obtain ⟨D,hD,h⟩ := signed_phase A
  refine ⟨200*D,by omega,?_⟩
  intro ι G _ _ _ p e hp _ hd S y hy hs ha hout c M hM he
  by_cases hm : M = 0
  · subst M
    refine ⟨fun _ => 0, by simp, ?_⟩
    intro I hi J hj heq z hz ez
    have : z = 0 := by simpa using hz
    simp [this]
  have hp' := (Fact.out : p.Prime).pos
  have he' : 100*D*M ≤ e := (Nat.mul_le_mul_right _ (by omega : 100*D ≤ 200*D)).trans he
  have hepos : 0 < e := lt_of_lt_of_le (by positivity) he'
  have : NeZero (p*e) := ⟨(Nat.mul_pos hp' hepos).ne'⟩
  obtain ⟨B,hB,h₁,h₂,φ,hφ⟩ := lift_scale hp' hD (by omega) he'
  obtain ⟨n,hn,x,hx,heq⟩ := h hd (Nat.dvd_mul_right p e) S y hy hs ha hout _
    (B*M) (hM.rescale φ hφ) h₁
  let r : ℚ := (n:ℚ)*B
  have hr : 0 < r := by unfold r; positivity
  refine ⟨fun i => (x i : ℚ) / r, ?_, ?_⟩
  · intro I hi
    rw [← sum_div, ← Int.cast_sum, abs_div, abs_of_pos hr, ← Int.cast_abs, div_le_iff₀ hr]
    have h3 : |∑ i ∈ I, x i| ≤ ((p*e:ℕ):ℤ) := by have := hx I hi; omega
    have h4 : p*e ≤ 200*D*M*(n*B) := by
      rw [mul_comm (200*D*M)]
      exact h₂.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hn))
    unfold r
    exact_mod_cast h3.trans (Int.ofNat_le.mpr h4)
  · intro I hi J hj hIJ z hz ez
    have hbound : |(B:ℤ)*z| ≤ ((B*M:ℕ):ℤ) := by
      rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg _)
    have hcongr := congrArg φ ez
    rw [hφ, map_sub, map_sum, map_sum] at hcongr
    have heq' := heq I hi J hj hIJ _ hbound hcongr
    rw [← sum_div, ← sum_div, ← sub_div, ← Int.cast_sum, ← Int.cast_sum, ← Int.cast_sub,
      heq', div_eq_iff hr.ne']
    unfold r
    push_cast
    ring

end RankThree
