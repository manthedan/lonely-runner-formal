module

public import UniformCount.SmallSubgroup
import Mathlib.Tactic.Ring

/-! Integer budgets for the first row. F controls the loss at each test,
J bounds the initial index. Every proper descent spends one credit. -/

public section
namespace UniformCount
open Finset

theorem test_constants {J F : ℕ} (hF : 1 ≤ F) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ n ≥ B, ∃ k C r : ℕ,
      4*k*F < n ∧ k/200+2 ≤ n ∧ n^3*(200^3*(2*J)) ≤ C*(k+200)^3 ∧
      0 < r ∧ C*(4*r*F) < k ∧ n ≤ B*r := by
  let C := (8*F)^3 * (200^3*(2*J))
  let L := C*4*F
  let B := 8*F*(2*L+2)
  have hB : 2 ≤ B := by
    have := Nat.le_mul_of_pos_right (8*F) (by omega : 0 < 2*L+2)
    unfold B
    omega
  refine ⟨2*B,by omega,?_⟩
  intro n hn
  let k := n / (8*F)
  let r := n / B
  have hr : 0 < r := Nat.div_pos (by omega) (by omega)
  have hsmall : k*(8*F) ≤ n := by rw [mul_comm]; exact Nat.mul_div_le ..
  have hbig : n < (k+1)*(8*F) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 8*F)).mp (by unfold k; omega)
  refine ⟨k,C,r,?_,?_,?_,hr,?_,?_⟩
  · rw [mul_comm 8, ← mul_assoc] at hsmall
    rw [mul_assoc]
    omega
  · have := Nat.le_mul_of_pos_right k (by omega : 0 < 8*F)
    omega
  · have h : n ≤ (8*F)*(k+200) := hbig.le.trans (by rw [mul_comm (8*F)]; exact Nat.mul_le_mul_right _ (by omega))
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 3)).trans
    unfold C
    rw [mul_pow]
    exact le_of_eq (by ring)
  · have h : (2*L+2)*r ≤ k := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 8*F)).mpr
      convert Nat.mul_div_le n B using 1
      unfold r B L
      ring
    have he : C*(4*r*F) = L*r := by unfold L; ring
    rw [Nat.add_mul, Nat.mul_assoc 2 L r] at h
    omega
  · have h : n < (n/B+1)*B := (Nat.div_lt_iff_lt_mul (by omega : 0 < B)).mp (by
      exact Nat.lt_succ_self (n/B))
    have hx : n < (r+1)*B := h
    rw [Nat.add_mul, Nat.one_mul] at hx
    have := Nat.le_mul_of_pos_left B hr
    rw [mul_assoc, mul_comm B]
    -- Use twice the scale for the reciprocal estimate.
    omega

theorem retained_mass {m n s r A : ℕ} (hn : 0 < n) (hr : (m+2)*n ≤ r)
    (hA : 4*(m+2) ≤ A) (hs : A*(r-s) ≤ r) : (m+1+(1:ℝ)/2)*n < s := by
  have h : 4*(m+2)*(r-s) ≤ r := (Nat.mul_le_mul_right _ hA).trans hs
  have hlen : (2*m+3)*n < 2*s := by
    by_contra! he
    have hl := Nat.mul_le_mul_left (4*(m+2)) (show r ≤ r-s+s by omega)
    have h₁ := Nat.mul_le_mul_left (4*m+6) hr
    have h₂ := Nat.mul_le_mul_left (2*(m+2)) he
    nlinarith
  have hz : ((2:ℝ)*m+3)*n < 2*(s:ℝ) := by exact_mod_cast hlen
  linarith

theorem spend_credit {J A F j r s t : ℕ} (hJ : 1 ≤ J) (hF : F = 2*A*J)
    (hj : j ≤ J) (hs : F*(r-s) ≤ 2*(J-j)*r) (ht : F*(s-t) ≤ 2*r) (hp : 1 ≤ j) :
    A*(r-t) ≤ r ∧ F*(r-t) ≤ 2*(J-(j-1))*r := by
  have hcost : F*(r-t) ≤ 2*(J-(j-1))*r := by
    apply (Nat.mul_le_mul_left F (show r-t ≤ r-s + (s-t) by omega)).trans
    rw [Nat.mul_add, show J-(j-1) = J-j+1 by omega, Nat.mul_add 2, Nat.add_mul]
    exact Nat.add_le_add hs (by simpa using ht)
  refine ⟨?_,hcost⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*J by omega)
  rw [← Nat.mul_assoc, show 2*J*A = F by rw [hF]; ring]
  exact hcost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le ..)))

end UniformCount
