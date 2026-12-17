module

public import RankThree.BooleanCancellation
import Mathlib.Tactic.Abel

/-! Newton expansion on the integer factor. This translates between a joint
degree bound and the weighted binomial tests of the cancellation proposition. -/

public section
namespace RankThree
open Finset
open scoped Classical

variable {A ι : Type} [AddCommMonoid A] {p d : ℕ}

private theorem int_shift_unique {f g : ℤ → ZMod p} (h0 : f 0 = g 0)
    (h : ∀ z, f (z + 1) - f z = g (z + 1) - g z) : ∀ z, f z = g z := by
  intro z
  induction z using Int.induction_on with
  | zero => exact h0
  | succ n ih =>
    specialize h n
    rw [ih] at h
    exact sub_left_inj.mp h
  | pred n ih =>
    specialize h (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    exact sub_right_inj.mp h

theorem DiffDegree.newton {F : A × ℤ → ZMod p} (hF : DiffDegree d F) :
    ∃ a : ℕ → A → ZMod p, (∀ j ≤ d, DiffDegree (d-j) (a j)) ∧
      ∀ x z, F (x,z) = ∑ j ∈ range (d+1), a j x * ((Ring.choose z j : ℤ) : ZMod p) := by
  induction d generalizing F with
  | zero =>
    refine ⟨fun _ x => F (x,0), fun j _ => by rw [Nat.zero_sub]; exact hF.comp (AddMonoidHom.inl _ _), ?_⟩
    intro x z
    simpa using hF (x,0) (0,z)
  | succ d ih =>
    obtain ⟨b, hb, hex⟩ := ih (hF (0,1))
    let a : ℕ → A → ZMod p
      | 0 => fun x => F (x,0)
      | j+1 => b j
    refine ⟨a, ?_, ?_⟩
    · rintro (_ | j) hj
      · exact hF.comp (AddMonoidHom.inl _ _)
      · rw [Nat.succ_sub_succ_eq_sub]
        exact hb j (by omega)
    intro x
    apply int_shift_unique
    · rw [sum_range_succ']
      simp [a]
    intro z
    have h := hex x z
    simp only [Prod.mk_add_mk, add_zero] at h
    conv_rhs => rw [sum_range_succ' _ (d+1), sum_range_succ' _ (d+1)]
    rw [h]
    simp only [a, Ring.choose_zero_right, Ring.choose_succ_succ, Int.cast_add, mul_add, sum_add_distrib]
    abel

theorem cancel_of_binomial (T : Finset ι) (y : ι → A) (w : Finset ι → ZMod p)
    (f : Finset ι → ℤ) (F : A × ℤ → ZMod p) (hF : DiffDegree d F)
    (hc : ∀ j ≤ d, ∀ R : A → ZMod p, DiffDegree (d-j) R →
      ∑ J ∈ T.powerset, w J * (R (∑ i ∈ J, y i) *
        ((Ring.choose (f J) j : ℤ) : ZMod p)) = 0) :
    ∑ J ∈ T.powerset, w J * F (∑ i ∈ J, y i, f J) = 0 := by
  obtain ⟨a, ha, he⟩ := hF.newton
  simp_rw [he, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun j hj => hc j (mem_range_succ_iff.mp hj) _ (ha j (mem_range_succ_iff.mp hj))

end RankThree
