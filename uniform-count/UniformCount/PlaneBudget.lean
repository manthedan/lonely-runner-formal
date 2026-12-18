module

public import UniformCount.PlanePhases
public import UniformCount.ProjectionBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Quantitative budgets. An arbitrary prescribed lower bound on the
class sizes in units of t absorbs all tests and the rounding error. -/

public section
namespace UniformCount.Columns

theorem budget (b B J R c H : ℕ) (hb : 1 ≤ b) (hJ : 1 ≤ J) (hH : 1 ≤ H) :
    ∃ D N : ℕ, ∀ n ≥ N, ∃ t, 1 ≤ t ∧ H*t ≤ n ∧ Budget n t b B J R c D := by
  let L := 2*H*c+c+1
  let F := R*H+L
  have hL : 0 < L := Nat.succ_pos _
  have hF : 1 ≤ F := by unfold F; omega
  obtain ⟨D,_,hD⟩ := test_constants (J := b*B*(b*J)) hF
  refine ⟨b*D,D+H+400,?_⟩
  intro n hn
  obtain ⟨k,C,r,hk,hkn,hc,hr,hC,hd⟩ := hD n (by omega)
  let t := n/H
  have ht : 1 ≤ t := Nat.div_pos (show H ≤ n by omega) hH
  have hnt : n ≤ 2*H*t := by
    have h : n < (t+1)*H := (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self _)
    rw [Nat.add_mul,one_mul,mul_comm t] at h
    rw [mul_assoc]
    have := Nat.le_mul_of_pos_right H ht
    omega
  refine ⟨t,ht,Nat.mul_div_le ..,hb,hJ,k,C,r,L,?_,hkn.trans (Nat.le_mul_of_pos_left _ hb),
    ?_,hr,hL,?_,by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hd,by unfold L; omega,?_⟩
  · apply (Nat.le_div_iff_mul_le hH).mpr
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ L)).trans hk.le
  · have h1 : k+200 ≤ n := by
      have := (Nat.le_mul_of_pos_right (4*k) hF).trans hk.le
      omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 from Nat.pow_pos (by omega))
    calc
      _ ≤ n^3*(200^3*(2*(b*B*(b*J)))) := by
        have : 0 ≤ n^3*b*B*(b*J) := Nat.zero_le _
        nlinarith
      _ ≤ C*(k+200)^3 := hc
      _ ≤ C*(k+200)*n^2 := by
        rw [pow_succ',← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left L _))) hC
  · exact (Nat.mul_le_mul_left c hnt).trans (by
      rw [← mul_assoc,mul_comm c]; exact Nat.mul_le_mul_right _ (by unfold L; omega))

theorem scaled_budget (b B J R c H L N E : ℕ) (hb : 1 ≤ b) (hJ : 1 ≤ J) (hH : 1 ≤ H) :
    ∃ D M : ℕ, ∀ n ≥ M, ∃ t, 1 ≤ t ∧ Budget n t b B J R c D ∧
      totalCost J b B N t + (R+L*(N*t+E+1)) ≤ n/H := by
  let P := totalCost J b B N 1 + (R+L*(N+E+1))+1
  have hp : 0 < P := Nat.succ_pos _
  obtain ⟨D,M,h⟩ := budget b B J R c (H*P) hb hJ (Nat.mul_pos hH hp)
  refine ⟨D,M,fun n hn => ?_⟩
  obtain ⟨t,ht,hsize,hb⟩ := h n hn
  refine ⟨t,ht,hb,le_trans ?_ ((Nat.le_div_iff_mul_le hH).mpr (show P*t*H ≤ n by
    rwa [mul_comm _ H,← mul_assoc]))⟩
  have eq : totalCost J b B N t = totalCost J b B N 1 * t := by unfold totalCost allowance; ring
  rw [eq]
  apply le_trans _ (Nat.mul_le_mul_right t (show totalCost J b B N 1 + (R+L*(N+E+1)) ≤ P from
    Nat.le_succ _))
  rw [Nat.add_mul,Nat.add_mul R,mul_assoc L]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.le_mul_of_pos_right _ ht)
    (Nat.mul_le_mul_left _ (by nlinarith))) _

end UniformCount.Columns
