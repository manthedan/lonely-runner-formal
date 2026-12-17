module

public import RankThree.Alternating
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Multiplicity

/-! Cancellation in the quotient when the lifted weights are integer-linear,
or when the degree is below p. -/

public section
namespace RankThree
open Finset
open scoped Classical

variable {ι G A : Type} [AddCommMonoid A] [AddCommGroup G] [Fintype G] {p q d : ℕ}
  [Fact p.Prime] [Module (ZMod p) G]

private theorem diff_iter_zero {F : A → ZMod p} (hF : DiffDegree d F) (v : A) :
    (fwdDiff v)^[d+1] F = 0 := by
  induction d generalizing F with
  | zero =>
    funext x
    simp [fwdDiff, hF x v]
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hF v)

/-- By the Gregory–Newton formula a period of p^k works in degree below p^k.
All intermediate binomial coefficients are zero in the field. -/
theorem DiffDegree.period_pow {F : A → ZMod p} (hF : DiffDegree d F) {k : ℕ}
    (hd : d < p ^ k) (x v : A) : F (x + (p ^ k) • v) = F x := by
  rw [shift_eq_sum_fwdDiff_iter v F (p^k) x, sum_eq_single 0]
  · simp
  · intro j _ hj
    by_cases he : j = p ^ k
    · have h := diff_iter_zero (hF.mono (show d ≤ p ^ k - 1 by omega)) v
      rw [show p ^ k - 1 + 1 = p ^ k by omega] at h
      simp [he, h]
    · have hz : ((p ^ k).choose j : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr ((Fact.out : p.Prime).dvd_choose_pow hj he)
      rw [nsmul_eq_mul, hz, zero_mul]
  · simp

theorem DiffDegree.period_prime {F : A → ZMod p} (hF : DiffDegree d F)
    (hd : d < p) (x v : A) : F (x + p • v) = F x := by
  simpa only [pow_one] using hF.period_pow (k := 1) (by simpa) x v

/-- The cost of the quotient zero indicator is exactly codimension times (p−1). -/
theorem DiffDegree.restrict_submodule (W : Submodule (ZMod p) G)
    {F : G × ℤ → ZMod p} (hF : DiffDegree d F) :
    DiffDegree (Module.finrank (ZMod p) (G ⧸ W) * (p - 1) + d)
      (fun x => if x.1 ∈ W then F x else 0) := by
  let B := Module.finBasis (ZMod p) (G ⧸ W)
  let l := fun i => ((B.coord i).comp W.mkQ).toAddMonoidHom.comp (AddMonoidHom.fst G ℤ)
  have h := hF.restrict_zeros l univ
  rw [card_univ, Fintype.card_fin] at h
  have he (x : G × ℤ) : (∀ i ∈ univ, l i x = 0) ↔ x.1 ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero, B.ext_elem_iff]
    simp [l, Module.Basis.coord_apply]
  simpa only [he] using h

theorem linear_cancel (W : Submodule (ZMod p) G) (hd : Module.finrank (ZMod p) G = 3)
    (T : Finset ι) (y : ι → G) (f : Finset ι → ℤ) (c : ι → ℤ)
    (hc : ∀ J ⊆ T, ∑ i ∈ J, y i ∈ W → f J = ∑ i ∈ J, c i)
    (d : ℕ) (F : G × ℤ → ZMod p) (hF : DiffDegree d F)
    (hT : d + (3 - Module.finrank (ZMod p) W)*(p-1) < T.card) :
    ∑ J ∈ T.powerset, (if (∑ i ∈ J, y i) ∈ W then
      (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0 := by
  have hdim := W.finrank_quotient_add_finrank
  rw [show 3 - Module.finrank (ZMod p) W = Module.finrank (ZMod p) (G ⧸ W) by omega,
    add_comm] at hT
  refine Eq.trans (sum_congr rfl ?_)
    ((hF.restrict_submodule W).alternating (fun i => (y i, c i)) T hT)
  intro J hJ
  have hp : (∑ i ∈ J, (y i, c i)) = (∑ i ∈ J, y i, ∑ i ∈ J, c i) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hp]
  by_cases h : ∑ i ∈ J, y i ∈ W
  · simp [h, hc J (mem_powerset.mp hJ) h]
  · simp [h]

theorem short_cancel (W : Submodule (ZMod p) G) (hd : Module.finrank (ZMod p) G = 3)
    (hq : 1 ≤ q) (T : Finset ι) (y : ι → G) (f : Finset ι → ℤ) (c : ι → ZMod (p*q))
    (hc : ∀ J ⊆ T, ∑ i ∈ J, y i ∈ W → (f J : ZMod (p*q)) = ∑ i ∈ J, c i)
    (d : ℕ) (F : G × ℤ → ZMod p) (hF : DiffDegree d F)
    (hT : d + (3 - Module.finrank (ZMod p) W)*(p-1) < T.card) (hdlt : d < p) :
    ∑ J ∈ T.powerset, (if (∑ i ∈ J, y i) ∈ W then
      (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0 := by
  let : NeZero (p*q) := ⟨(Nat.mul_pos (Fact.out : p.Prime).pos hq).ne'⟩
  let a := fun i => ((c i).val : ℤ)
  refine Eq.trans (sum_congr rfl ?_) (linear_cancel W hd T y (fun J => ∑ i ∈ J, a i)
    a (fun _ _ _ => rfl) d F hF hT)
  intro J hJ
  split
  next hy =>
    have he : ((∑ i ∈ J, a i : ℤ) : ZMod (p*q)) = f J := by
      rw [hc J (mem_powerset.mp hJ) hy, Int.cast_sum]
      simp [a]
    obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    have hu : (∑ i ∈ J, y i, f J) =
        (∑ i ∈ J, y i, ∑ i ∈ J, a i) + p • ((0 : G), (q : ℤ)*b) := by
      rw [Prod.smul_mk, smul_zero, nsmul_eq_mul, ← mul_assoc, ← Int.natCast_mul, ← hb]
      simp
    rw [hu, hF.period_prime hdlt]
  next => rfl

end RankThree
