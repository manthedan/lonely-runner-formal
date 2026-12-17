module

public import RankThree.PlaneLift
public import RankThree.UnwrapPlane
public import RankThree.Reduction
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A rational lift in the plane, written with a common denominator. -/
public section
namespace RankThree
open Finset

theorem scaled_lift : ∃ C : ℕ, C = 100 * phaseBound (10^30) ∧ 1 ≤ C ∧ ∀ {p q : ℕ} [Fact p.Prime], 1 ≤ q →
    ∀ M : ℤ, 0 ≤ M → (C:ℤ)*M < ((p*q : ℕ):ℤ) →
    ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [Module (ZMod p) G]
      (S : Finset ι) (y : ι → G), Balanced p S y → S.card ≤ 90*p →
    ∀ (c : ι → ZMod (p*q)) (f : Finset ι → ℤ),
      (∀ I ⊆ S, ∑ i ∈ I, y i = 0 →
        |f I| ≤ M ∧ (f I : ZMod (p*q)) = ∑ i ∈ I, c i) →
      ∃ n : ℕ, 1 ≤ n ∧ ∃ x : ι → ℤ, ∀ I ⊆ S, ∑ i ∈ I, y i = 0 →
        (n : ℤ) * f I = ∑ i ∈ I, x i := by
  obtain ⟨D,ed,hD,hu⟩ := uniform_phase
  refine ⟨100*D, congrArg (100 * ·) ed, by omega, ?_⟩
  clear ed
  intro p q hp hq M hm hCM ι G _ _ _ _ S y h hs c f hf
  have hp' := (Fact.out : p.Prime).pos
  have he := Nat.mul_pos hp' (by omega : 0 < q)
  have : NeZero (p*q) := ⟨he.ne'⟩
  have hbig : 100 * D * M ≤ ((p*q : ℕ) : ℤ) := by
    rw [Int.natCast_mul, Nat.cast_ofNat] at hCM
    exact hCM.le
  have hh : (D : ℤ)*(4*M) ≤ ((p*q : ℕ) : ℤ) := by
    rw [mul_left_comm]
    rw [mul_assoc] at hbig
    have : 0 ≤ (D:ℤ)*M := by positivity
    omega
  obtain ⟨R,hr,hc,n,hn,hn',χ,hχ⟩ := hu h (Nat.dvd_mul_right p q) hh c f hf
  let v := fun i => n • c i + χ (y i)
  let g := fun I => (n : ℤ) * f I
  have hg (I : Finset ι) (hi : I ⊆ S) (hz : ∑ i ∈ I, y i = 0) :
      100*|g I| ≤ ((p*q : ℕ) : ℤ) ∧ (g I : ZMod (p*q)) = ∑ i ∈ I, v i := by
    obtain ⟨hb,heq⟩ := hf I hi hz
    constructor
    · unfold g
      rw [abs_mul, Nat.abs_cast, ← mul_assoc]
      apply le_trans _ hbig
      gcongr
    · unfold g v
      rw [Int.cast_mul, Int.cast_natCast, heq, sum_add_distrib, ← map_sum, hz, map_zero,
        add_zero, sum_nsmul, nsmul_eq_mul]
  exact ⟨n,hn,h.unwrap hs R hr hc v g he hg hχ⟩

end RankThree
