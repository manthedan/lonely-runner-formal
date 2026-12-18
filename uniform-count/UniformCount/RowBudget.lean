module

public import UniformCount.RowDescent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Choose test constants after seeing the first row bound. The scale
A, which controls total loss and short-zero slack, is fixed earlier. -/

public section
namespace UniformCount.Row

theorem constants (A B J X : ℕ) (hA : 0 < A) :
    ∃ D N : ℕ, ∀ n ≥ N, ∃ t k C r L : ℕ,
      4*k*(2*B+3) ≤ t ∧ k/200+2 ≤ n ∧ B*n^2*(200^2*(2*J)) ≤ C*(k+200)^2 ∧
      0 < r ∧ C*(4*r*L) < k ∧ n ≤ D*r ∧ 0 < L ∧ X*n * cost B ≤ L*t ∧
      t+1 ≤ n ∧ (2*B+1)*cutoff B J t ≤ n/A ∧ 2*(J*B)*t ≤ n/A ∧
      (t+1)*B+B+1+t ≤ n/A ∧ (2*B+1)*B + (B+1) ≤ n/A := by
  let P := (2*B+1)*cutoff B J 1 + 2*(J*B) + (2*B+B+2) + ((2*B+1)*B+(B+1))
  let F := A*P
  let L := 2*F*X*cost B+1
  let Q := (2*B+3)*F+L
  have hP : 0 < P := by unfold P; omega
  have hF : 0 < F := Nat.mul_pos hA hP
  have hL : 0 < L := Nat.succ_pos _
  have hQ : 1 ≤ Q := by unfold Q; omega
  obtain ⟨D,_,hD⟩ := test_constants (J := B*J) hQ
  refine ⟨D,D+F+400,?_⟩
  intro n hn
  obtain ⟨k,C,r,hk,hk',hc,hr,hC,hd⟩ := hD n (by omega)
  let t := n/F
  have ht : 1 ≤ t := Nat.div_pos (by omega) hF
  have hnt : n ≤ 2*F*t := by
    have h : n < (t+1)*F := (Nat.div_lt_iff_lt_mul hF).mp (Nat.lt_succ_self _)
    rw [Nat.add_mul,one_mul,mul_comm t] at h
    rw [mul_assoc]
    have := Nat.le_mul_of_pos_right F ht
    omega
  have hkt : 4*k*(2*B+3) ≤ t := by
    apply (Nat.le_div_iff_mul_le hF).mpr
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ L)).trans hk.le
  have hpt : P*t ≤ n/A := by
    apply (Nat.le_div_iff_mul_le hA).mpr
    rw [mul_comm,← mul_assoc]
    exact Nat.mul_div_le n F
  have h1 : k+200 ≤ n := by
    have := (Nat.le_mul_of_pos_right (4*k) hQ).trans hk.le
    omega
  refine ⟨t,k,C,r,L,hkt,hk',?_,hr,?_,hd,hL,?_,?_,?_,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    calc
      _ ≤ n^3*(200^3*(2*(B*J))) := by
        have : 0 ≤ B*J*n^3 := Nat.zero_le _
        nlinarith
      _ ≤ C*(k+200)^3 := hc
      _ ≤ C*(k+200)^2*n := by
        rw [pow_succ,← mul_assoc]; exact Nat.mul_le_mul_left _ h1
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left L _))) hC
  · calc
      _ ≤ X*(2*F*t)*cost B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnt)
      _ = 2*F*X*cost B*t := by ring
      _ ≤ L*t := Nat.mul_le_mul_right _ (Nat.le_succ _)
  · have := (Nat.le_mul_of_pos_right (4*k) hQ).trans_lt hk
    have h : 2*t ≤ n := by
      have h2 : 2 ≤ F := (show 2 ≤ P by unfold P; omega).trans (Nat.le_mul_of_pos_left _ hA)
      exact (Nat.mul_le_mul_right _ h2).trans (Nat.mul_div_le n F)
    omega
  · have hcut : cutoff B J t ≤ cutoff B J 1*t := by
      unfold cutoff
      nlinarith
    apply (Nat.mul_le_mul_left _ hcut).trans
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (show (2*B+1)*cutoff B J 1 ≤ P by unfold P; omega)).trans hpt
  · exact (Nat.mul_le_mul_right _ (show 2*(J*B) ≤ P by unfold P; omega)).trans hpt
  · apply le_trans _ ((Nat.mul_le_mul_right t (show 2*B+B+2 ≤ P by unfold P; omega)).trans hpt)
    nlinarith
  · exact (show (2*B+1)*B+(B+1) ≤ P by unfold P; omega).trans
      ((Nat.le_mul_of_pos_right _ ht).trans hpt)

end UniformCount.Row
