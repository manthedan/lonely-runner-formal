module

public import UniformCount.BooleanBinomial
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring

/-! Polynomial separation, cyclic selection §6. Signed binomial
coefficients recover the quotient modulo a prime at multiples of any of its powers, even for
negative coordinates. All degree bounds are Boolean difference bounds. -/

public section
namespace UniformCount
open Finset

namespace DiffDegree
variable {A R I : Type} [AddCommMonoid A] [CommRing R]

theorem sum_bound (S : Finset I) (f : I → A → R) {d : ℕ}
    (h : ∀ i ∈ S, DiffDegree d (f i)) :
    DiffDegree d (fun a => ∑ i ∈ S, f i a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (const (A := A) d (0:R))
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem prod_bound (S : Finset I) (f : I → A → R) (d : I → ℕ)
    (h : ∀ i, DiffDegree (d i) (f i)) :
    DiffDegree (∑ i ∈ S, d i) (fun a => ∏ i ∈ S, f i a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (const (A := A) 0 (1:R))
  | @insert i S hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h i).mul ih

end DiffDegree

namespace Columns
variable {p : ℕ} {I J : Type} [Fintype J]

theorem power_carry (hp : p.Prime) {n k : ℕ} (hn : n = p^k) (x : ℤ) :
    ((Ring.choose ((n:ℤ)*x) n : ℤ) : ZMod p) = x := by
  have hn0 : n ≠ 0 := hn ▸ pow_ne_zero _ hp.ne_zero
  let f (x : ℤ) := ((Ring.choose x n : ℤ) : ZMod p)
  have step (u : ℤ) : f (u+n) = f u + 1 := by
    unfold f
    rw [Ring.add_choose_eq n (Commute.all ..),Int.cast_sum,
      sum_eq_add_of_mem (n,0) (0,n) (by simp) (by simp) (by simp [hn0])]
    · simp [Ring.choose_natCast]
    rintro ⟨i,j⟩ hij ⟨hi,hj⟩
    rw [mem_antidiagonal] at hij
    change i+j = n at hij
    have h0 : j ≠ 0 := by rintro rfl; exact hi (Prod.ext hij rfl)
    have h1 : j ≠ n := by rintro rfl; exact hj (Prod.ext (by simp at hij; exact hij) rfl)
    have hz : (n.choose j : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr
      (by subst n; exact hp.dvd_choose_pow h0 h1)
    simp [Ring.choose_natCast,hz]
  change f _ = _
  induction x using Int.induction_on with
  | zero => simp [f,show Ring.choose (0:ℤ) n = 0 by cases n; exact (hn0 rfl).elim; simp]
  | succ t ih => rw [mul_add,mul_one,step,ih,Int.cast_add,Int.cast_one]
  | pred t ih =>
    have h := step ((n:ℤ)*(- (t:ℤ)-1))
    rw [show (n:ℤ)*(- (t:ℤ)-1)+n = (n:ℤ)*(- (t:ℤ)) by ring,ih] at h
    rw [Int.cast_sub,Int.cast_one,eq_sub_iff_add_eq]; exact h.symm

theorem signed_carry (hp : p.Prime) (x : ℤ) :
    ((Ring.choose ((p:ℤ)*x) p : ℤ) : ZMod p) = x := power_carry hp (pow_one p).symm x

omit [Fintype J] in
theorem polynomial_degree {n : ℕ} (P : MvPolynomial J ℤ) :
    DiffDegree (n*P.totalDegree) (fun x : J → ℤ =>
      ((MvPolynomial.eval (fun j => Ring.choose (x j) n) P : ℤ) : ZMod p)) := by
  simp only [MvPolynomial.eval_eq,Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_pow]
  apply DiffDegree.sum_bound
  intro d hd
  have h := DiffDegree.prod_bound d.support
    (fun j (x : J → ℤ) => ((Ring.choose (x j) n : ℤ) : ZMod p) ^ d j)
    (fun j => n*d j) (fun j => ((DiffDegree.int_choose n).comp (Pi.evalAddMonoidHom (fun _ : J => ℤ) j)).pow _)
  apply ((DiffDegree.const 0 (P.coeff d : ZMod p)).mul h).mono
  rw [zero_add,← mul_sum]
  exact Nat.mul_le_mul_left _ (MvPolynomial.le_totalDegree hd)

theorem avoid_power (hp : p.Prime) {n k : ℕ} (hn : n = p^k) (P : MvPolynomial J ℤ)
    (h0 : ((MvPolynomial.eval 0 P : ℤ) : ZMod p) ≠ 0) (a : I → J → ℤ)
    (S : Finset I) (hs : Fintype.card J*(n-1)+n*P.totalDegree < S.card) :
    ∃ T ⊆ S, T.Nonempty ∧ ∃ x : J → ℤ, ∑ i ∈ T, a i = n • x ∧ ((MvPolynomial.eval x P : ℤ) : ZMod p) ≠ 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hn0 : n ≠ 0 := hn ▸ pow_ne_zero _ hp.ne_zero
  let f (j : J) (x : J → ℤ) := if (x j : ZMod n) = 0 then (1:ZMod p) else 0
  have deg : DiffDegree (Fintype.card J*(n-1)) (fun x => ∏ j, f j x) := by
    simpa using DiffDegree.prod_bound univ f (fun _ => n-1) (fun j =>
      (DiffDegree.zmod_zero k hn).comp
        ((Int.castAddHom (ZMod n)).comp (Pi.evalAddMonoidHom (fun _ : J => ℤ) j)))
  have hz := (deg.mul (polynomial_degree P)).alternating a S hs
  by_contra! hfail
  rw [sum_eq_single (∅ : Finset I)] at hz
  · apply h0
    simpa [f,show Ring.choose (0:ℤ) n = 0 by cases n; exact (hn0 rfl).elim; simp,show (fun _ : J => (0:ℤ)) = 0 from rfl] using hz
  · intro T ht hne
    let u := ∑ i ∈ T, a i
    by_cases h : ∀ j, (u j : ZMod n) = 0
    · choose x hx using fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (h j)
      have he : u = n • x := funext fun j => by simp [hx j]
      have hv := hfail T (mem_powerset.mp ht) (ne_empty_iff_nonempty.mp hne) x he
      have hc : ((MvPolynomial.eval (fun j => Ring.choose (u j) n) P : ℤ) : ZMod p) =
          ((MvPolynomial.eval x P : ℤ) : ZMod p) := by
        simp only [MvPolynomial.eval_eq,Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_pow,
          hx,power_carry hp hn]
      rw [hc,hv,mul_zero,mul_zero]
    push Not at h
    obtain ⟨j,hj⟩ := h
    rw [prod_eq_zero (mem_univ j) (show f j u = 0 by simp [f,hj]),zero_mul,mul_zero]
  simp

theorem avoid_polynomial (hp : p.Prime) (P : MvPolynomial J ℤ)
    (h0 : ((MvPolynomial.eval 0 P : ℤ) : ZMod p) ≠ 0) (a : I → J → ℤ)
    (S : Finset I) (hs : Fintype.card J*(p-1)+p*P.totalDegree < S.card) :
    ∃ T ⊆ S, T.Nonempty ∧ ∃ x : J → ℤ, ∑ i ∈ T, a i = p • x ∧ MvPolynomial.eval x P ≠ 0 := by
  obtain ⟨T,ht,hne,x,hx,he⟩ := avoid_power hp (pow_one p).symm P h0 a S hs
  exact ⟨T,ht,hne,x,hx,fun h => he (by rw [h,Int.cast_zero])⟩

end Columns
end UniformCount
