module

public import RankThree.ShortCancel
public import RankThree.BooleanNewton
import Mathlib.Tactic.Ring

/-! Cancellation for degrees below the p-primary part of the modulus,
and for additive lifts with denominators prime to p. -/

public section
namespace RankThree
open Finset
open scoped Classical

variable {ι G : Type} [AddCommGroup G] [Fintype G] {p q : ℕ}
  [Fact p.Prime] [Module (ZMod p) G]

/-- Integer labels need only agree modulo a p-power larger than the degree. -/
theorem periodic_cancel (W : Submodule (ZMod p) G) (hd : Module.finrank (ZMod p) G = 3)
    (T : Finset ι) (y : ι → G) (f : Finset ι → ℤ) (a : ι → ℤ) (k : ℕ)
    (hc : ∀ J ⊆ T, ∑ i ∈ J, y i ∈ W → ((p^k : ℕ) : ℤ) ∣ f J - ∑ i ∈ J, a i)
    (d : ℕ) (F : G × ℤ → ZMod p) (hF : DiffDegree d F)
    (hT : d + (3 - Module.finrank (ZMod p) W)*(p-1) < T.card) (hdlt : d < p^k) :
    ∑ J ∈ T.powerset, (if (∑ i ∈ J, y i) ∈ W then
      (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0 := by
  refine Eq.trans (sum_congr rfl ?_) (linear_cancel W hd T y (fun J => ∑ i ∈ J, a i)
    a (fun _ _ _ => rfl) d F hF hT)
  intro J hJ
  split
  next hy =>
    obtain ⟨b, hb⟩ := hc J (mem_powerset.mp hJ) hy
    have hu : (∑ i ∈ J, y i, f J) =
        (∑ i ∈ J, y i, ∑ i ∈ J, a i) + p^k • ((0 : G), b) := by
      rw [Prod.smul_mk, smul_zero, nsmul_eq_mul, ← hb]
      simp
    rw [hu, hF.period_pow hdlt]
  next => rfl

theorem power_cancel (W : Submodule (ZMod p) G) (hd : Module.finrank (ZMod p) G = 3)
    (hq : 1 ≤ q) (k : ℕ) (hk : p^k ∣ q) (T : Finset ι) (y : ι → G) (f : Finset ι → ℤ) (c : ι → ZMod (p*q))
    (hc : ∀ J ⊆ T, ∑ i ∈ J, y i ∈ W → (f J : ZMod (p*q)) = ∑ i ∈ J, c i)
    (d : ℕ) (F : G × ℤ → ZMod p) (hF : DiffDegree d F)
    (hT : d + (3 - Module.finrank (ZMod p) W)*(p-1) < T.card) (hdlt : d < p^(k+1)) :
    ∑ J ∈ T.powerset, (if (∑ i ∈ J, y i) ∈ W then
      (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0 := by
  let : NeZero (p*q) := ⟨(Nat.mul_pos (Fact.out : p.Prime).pos hq).ne'⟩
  let a := fun i => ((c i).val : ℤ)
  refine periodic_cancel W hd T y f a (k+1) ?_ d F hF hT hdlt
  intro J hJ hy
  have he : ((∑ i ∈ J, a i : ℤ) : ZMod (p*q)) = f J := by
    rw [hc J hJ hy, Int.cast_sum]
    simp [a]
  have hdiv : p^(k+1) ∣ p*q := by rw [pow_succ']; exact Nat.mul_dvd_mul_left _ hk
  exact dvd_trans (Int.natCast_dvd_natCast.mpr hdiv)
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he)

/-- The linear lift may have a common denominator prime to p. Reduce its
inverse modulo a sufficiently large p-power and apply periodicity. -/
theorem local_cancel (W : Submodule (ZMod p) G) (hd : Module.finrank (ZMod p) G = 3)
    (T : Finset ι) (y : ι → G) (f : Finset ι → ℤ) (a : ι → ℤ) (r : ℕ)
    (hr : r.Coprime p) (hc : ∀ J ⊆ T, ∑ i ∈ J, y i ∈ W → (r : ℤ) * f J = ∑ i ∈ J, a i)
    (d : ℕ) (F : G × ℤ → ZMod p) (hF : DiffDegree d F)
    (hT : d + (3 - Module.finrank (ZMod p) W)*(p-1) < T.card) :
    ∑ J ∈ T.powerset, (if (∑ i ∈ J, y i) ∈ W then
      (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0 := by
  obtain ⟨u,v,hu⟩ := (hr.pow_right d).isCoprime
  refine periodic_cancel W hd T y f (fun i => u * a i) d ?_ d F hF hT
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  intro J hJ hy
  rw [← mul_sum, ← hc J hJ hy]
  refine ⟨v * f J, ?_⟩
  calc
    _ = (1 - u * r) * f J := by ring
    _ = _ := by rw [sub_eq_of_eq_add' hu.symm]; ring

end RankThree
