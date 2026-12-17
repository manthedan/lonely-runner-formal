module

public import RankThree.PeriodPower
import Mathlib.Tactic.Ring

/-! Clear denominators in a rational lift, then remove every factor of p
from the common denominator using the two-digit obstruction. -/

public section
namespace RankThree
open Finset

variable {ι : Type} {p : ℕ} [Fact p.Prime]

theorem digit_descent (S : Finset ι) (P : Finset ι → Prop)
    (hkill : ∀ x : ι → ℤ, (∀ I ⊆ S, P I → (p : ℤ)^2 ∣ ∑ i ∈ I, x i) →
      ∀ i ∈ S, (x i : ZMod p) = 0)
    (f : Finset ι → ℤ) (c : ι → ℤ)
    (hc : ∀ I ⊆ S, P I → (p : ℤ) ∣ f I - ∑ i ∈ I, c i)
    (r : ℕ) (hr : 0 < r) (a : ι → ℤ)
    (ha : ∀ I ⊆ S, P I → (r : ℤ) * f I = ∑ i ∈ I, a i) :
    ∃ (s : ℕ) (b : ι → ℤ), s.Coprime p ∧
      ∀ I ⊆ S, P I → (s : ℤ) * f I = ∑ i ∈ I, b i := by
  have hp := (Fact.out : p.Prime)
  induction r using Nat.strong_induction_on generalizing a with
  | ind r ih =>
    by_cases hpr : p ∣ r
    · let x := fun i => a i - (r : ℤ) * c i
      have hd : (p : ℤ) ∣ r := Int.natCast_dvd_natCast.mpr hpr
      have h₀ : ∀ I ⊆ S, P I → (p : ℤ)^2 ∣ ∑ i ∈ I, x i := by
        intro I hi hP
        unfold x
        rw [sq, sum_sub_distrib, ← mul_sum, ← ha I hi hP, ← mul_sub]
        exact mul_dvd_mul hd (hc I hi hP)
      have h₁ (i : ι) (hi : i ∈ S) : (p : ℤ) ∣ a i := by
        have hi' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hkill x h₀ i hi)
        simpa only [x, sub_add_cancel] using dvd_add hi' (dvd_mul_of_dvd_left hd (c i))
      refine ih (r / p) (Nat.div_lt_self hr hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hr hpr) hp.pos) (fun i => a i / (p : ℤ)) ?_
      intro I hi hP
      apply mul_left_cancel₀ (Int.natCast_pos.mpr hp.pos).ne'
      rw [← mul_assoc, ← Int.natCast_mul, Nat.mul_div_cancel' hpr, ha I hi hP, mul_sum]
      exact sum_congr rfl fun i h => (Int.mul_ediv_cancel' (h₁ i (hi h))).symm
    exact ⟨r, a, (hp.coprime_iff_not_dvd.mpr hpr).symm, ha⟩

end RankThree
