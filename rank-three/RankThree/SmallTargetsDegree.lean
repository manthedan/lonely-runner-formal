module

public import RankThree.ShortCancel
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Multiplicity

/-! Degree estimates for lifting through a small set of target fibers. -/

public section
namespace RankThree
open Finset

variable {A : Type} [AddCommMonoid A] {p d : ℕ} [Fact p.Prime]

private theorem iter_degree {F : A → ZMod p} (hF : DiffDegree d F)
    {k : ℕ} (hk : k ≤ d) (v : A) : DiffDegree (d-k) ((fwdDiff v)^[k] F) := by
  induction k generalizing d F with
  | zero => simpa using hF
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Function.iterate_succ_apply, Nat.succ_sub_succ_eq_sub]
      exact ih (hF v) (by omega)

/-- A difference in a direction divisible by p lowers degree by p. -/
theorem DiffDegree.prime_difference {F : A → ZMod p} (hF : DiffDegree d F)
    (hp : p ≤ d) (v : A) : DiffDegree (d-p) (fun z => F (z + p • v) - F z) := by
  convert iter_degree hF hp v using 1
  funext z
  rw [shift_eq_sum_fwdDiff_iter v F p z, sum_range_succ, sum_eq_single 0]
  · simp
  · intro j hj hn
    have h₀ : p ∣ p.choose j := by
      simpa using (Fact.out : p.Prime).dvd_choose_pow (n := 1) hn
        (by simpa using (mem_range.mp hj).ne)
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr h₀, zero_mul]
  · simp [(Fact.out : p.Prime).pos]

/-- Interpolate the indicator for one value on D, using only |D|−1 degrees. -/
theorem target_indicator (D : Finset (ZMod p)) (u : ZMod p) :
    ∃ P : ZMod p → ZMod p, DiffDegree (D.card-1) P ∧
      ∀ t ∈ D, P t = if t = u then 1 else 0 := by
  by_cases hu : u ∈ D
  · let a (i x : ZMod p) := (x - i) * (u - i)⁻¹
    have hb (s : Finset (ZMod p)) : DiffDegree s.card (fun x => ∏ i ∈ s, a i x) := by
      induction s using Finset.induction_on with
      | empty => simp only [prod_empty]; exact DiffDegree.const _ _
      | @insert i s hi ih =>
        have hi' : DiffDegree 1 (a i) :=
          ((DiffDegree.linear (AddMonoidHom.id (ZMod p))).sub (DiffDegree.const _ i)).mul
            (DiffDegree.const 0 ((u-i)⁻¹))
        simp only [card_insert_of_notMem hi, prod_insert hi, Nat.add_comm s.card 1]
        exact hi'.mul ih
    refine ⟨_, (card_erase_of_mem hu) ▸ hb (D.erase u), ?_⟩
    intro t ht
    by_cases h : t = u
    · subst t
      rw [ite_eq_left rfl]
      exact prod_eq_one fun i hi => mul_inv_cancel₀ (sub_ne_zero.mpr (mem_erase.mp hi).1.symm)
    · rw [ite_eq_right h]
      exact prod_eq_zero (mem_erase.mpr ⟨h, ht⟩) (by simp [a])
  · exact ⟨_, DiffDegree.const _ 0, fun t ht => by
      rw [ite_eq_right (show t ≠ u from fun he => hu (he ▸ ht))]⟩

end RankThree
