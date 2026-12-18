module

public import UniformCount.Power
public import UniformCount.Marks
public import UniformCount.Minimal
public import UniformCount.Aperiodic
public import UniformCount.PrimeKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! The bounded part of the induction, carried out only at prime powers.
Deleting a short block uses half the available surplus. -/

@[expose] public section
namespace UniformCount
open Finset

def FixedPower (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p k : ℕ, p.Prime → N ≤ p^k → CountAt (p^k) m ε

theorem first_power : FixedPower 1 := by
  intro ε hε
  refine ⟨1, ?_⟩
  intro p k hp hn q _ _ G _ _ ι π _ _ he r a hr
  have hx : 3 * (p^k) < r := by
    have hpos : (0 : ℝ) < ↑(p^k : ℕ) := by positivity
    have ht : (3 : ℝ) * ↑(p^k : ℕ) < ↑r := by
      rw [Nat.cast_one] at hr
      linarith [mul_pos hε hpos]
    exact_mod_cast ht
  obtain ⟨s, hs, hz⟩ := power_zero hp k k rfl rfl (fun i => π (a i)) (by omega)
  exact one_mark he a s hs hz

def Through (B : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p k : ℕ, p.Prime → N ≤ p^k →
    ∀ m : ℕ, 1 ≤ m → m ≤ B → CountAt (p^k) m ε

theorem power_step {m : ℕ} (hm : 1 ≤ m) (ih : Through m)
    (hl : ProjectionCase (m+1)) : FixedPower (m+1) := by
  intro ε hε
  obtain ⟨N, hN⟩ := ih (ε/2) (by positivity)
  obtain ⟨M, hM⟩ := hl ε hε
  refine ⟨max N M, ?_⟩
  intro p k hp hpk q hq hmq G _ _ ι π hi hs he r a hr
  have hprev := hN p k hp (le_of_max_le_left hpk)
  have hpos : (0 : ℝ) < ↑(p^k : ℕ) := by have := hp.pos; positivity
  by_cases hpq : q = p
  · subst q
    apply prime_count hp k rfl ι π hs he a
    have hlt : ((↑(m+1 : ℕ) : ℝ) + 2) * ↑(p^k : ℕ) < r := by
      linarith [mul_pos hε hpos]
    have ht : ((m+1)+2)*p^k < r := by exact_mod_cast hlt
    omega
  change Success ι a (m+1)
  by_contra hf
  have hlong : ∀ s : Finset (Fin r), s.Nonempty → ∑ i ∈ s, π (a i) = 0 →
      (1 + ε/2) * ↑(p^k : ℕ) < (s.card : ℝ) := by
    intro s hne hz
    apply lt_of_not_ge
    intro hsmall
    refine hf (delete_step he a s hne hz ?_)
    intro b
    apply hprev m hm le_rfl q hq (by omega) G ι π hi hs he _ b
    have hsr : s.card ≤ r := by simpa using s.card_le_univ
    rw [Nat.cast_sub hsr]
    rw [Nat.cast_add, Nat.cast_one] at hr
    linarith
  obtain ⟨A, hA, h0, ha, hu⟩ :=
    residual_marks hε hm hmq (hprev m hm le_rfl) ι π hi hs he a hr hf
  refine hM p k hp (le_of_max_le_right hpk) q hmq hpq G ι π hi hs he r a hr
    hlong A hA h0 ?_ ha hu
  refine aperiodic hq (by omega : 2 ≤ m + 1)
    (fun l h₁ h₂ => hprev l h₁ (by omega)) ι π hi hs he a ?_ A hA h0 ha
  rw [Nat.add_sub_cancel]
  rw [Nat.cast_add, Nat.cast_one] at hr
  linarith [mul_pos hε hpos]

/-- Accumulate the maximum of finitely many cutoffs without evaluating
the (very large) bound on the number of marks. -/
theorem finite_powers (B : ℕ) (hl : ∀ m : ℕ, 2 ≤ m → m ≤ B → ProjectionCase m) :
    Through B := by
  induction B with
  | zero => exact fun _ _ => ⟨0, fun _ _ _ _ _ hm hb => by omega⟩
  | succ B ih =>
    have prev := ih (fun m hm hb => hl m hm (by omega))
    have next : FixedPower (B+1) := by
      by_cases hb : B = 0
      · subst B; exact first_power
      exact power_step (by omega) prev (hl _ (by omega) le_rfl)
    intro ε hε
    obtain ⟨N, hN⟩ := prev ε hε
    obtain ⟨M, hM⟩ := next ε hε
    refine ⟨max N M, ?_⟩
    intro p k hp hn m hm hb
    rcases eq_or_lt_of_le hb with rfl | hlt
    · exact hM p k hp (le_of_max_le_right hn)
    exact hN p k hp (le_of_max_le_left hn) m hm (by omega)

end UniformCount
