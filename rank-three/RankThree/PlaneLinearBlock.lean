module

public import RankThree.TopSlope
public import RankThree.ReserveDegree
public import RankThree.AlternatingShift
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring

/-! A block with a nonzero alternating count determines a linear rule for
every additional label, including a sum of several outside positions. -/

@[expose] public section
namespace RankThree
open Finset Module Polynomial
open scoped Classical
variable {ι G : Type} [AddCommGroup G] {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

noncomputable def signedCount (p : ℕ) (y : ι → G) (Q : Finset ι) : ZMod p :=
  ∑ U ∈ Q.powerset, (-1 : ZMod p)^U.card * (if ∑ i ∈ U, y i = 0 then 1 else 0)

theorem diff_linear {f : G → ZMod p} (hd : DiffDegree 1 f) (h0 : f 0 = 0) :
    ∃ l : G →ₗ[ZMod p] ZMod p, ∀ g, l g = f g := by
  have ha (x y : G) : f (x+y) = f x + f y := by
    have h := hd y 0 x
    dsimp only at h
    rw [zero_add, zero_add, h0, sub_zero] at h
    exact sub_eq_iff_eq_add'.mp h
  let l := AddMonoidHom.mk' f ha
  refine ⟨{ l with map_smul' := ?_ }, fun _ => rfl⟩
  intro t x
  change l (t • x) = t • l x
  rw [← ZMod.natCast_zmod_val t, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

variable [Fintype G]

theorem block_linear (Q : Finset ι) (y : ι → G) (v : ι → ZMod p)
    (hc : Q.card = finrank (ZMod p) G * (p-1)) (hn : signedCount p y Q ≠ 0)
    (hz : ∀ I ⊆ Q, ∑ i ∈ I, y i = 0 → ∑ i ∈ I, v i = 0) :
    ∃ l : G →ₗ[ZMod p] ZMod p, ∀ (g : G) (z : ZMod p),
      (∀ I ⊆ Q, (∑ i ∈ I, y i) + g = 0 → (∑ i ∈ I, v i) + z = 0) → z = l g := by
  obtain ⟨δ, hd, h1, h0⟩ := Reserve.point_indicator (p := p) (0 : G)
  let f (u : G × ZMod p) := δ u.1 * u.2
  have hf : DiffDegree (Q.card + 1) f := by
    rw [hc]
    exact (hd.comp (AddMonoidHom.fst G (ZMod p))).mul
      (DiffDegree.linear (AddMonoidHom.snd G (ZMod p)))
  let a (i : ι) := (y i, v i)
  let L (x : G × ZMod p) := ∑ I ∈ Q.powerset, (-1 : ZMod p)^I.card * f ((∑ i ∈ I, a i) + x)
  have hL : DiffDegree 1 L := by
    simpa only [Nat.add_sub_cancel_left] using hf.alternating_shift a Q (by omega)
  have he (g : G) (z : ZMod p) : L (g,z) = ∑ I ∈ Q.powerset, (-1 : ZMod p)^I.card *
      (δ ((∑ i ∈ I, y i) + g) * ((∑ i ∈ I, v i) + z)) := by
    simp only [L, f, a, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum]
  have hv (g : G) (z : ZMod p)
      (h : ∀ I ⊆ Q, (∑ i ∈ I, y i) + g = 0 → (∑ i ∈ I, v i) + z = 0) : L (g,z) = 0 := by
    rw [he]
    apply sum_eq_zero
    intro I hi
    by_cases h' : (∑ i ∈ I, y i) + g = 0
    · rw [h I (mem_powerset.mp hi) h', mul_zero, mul_zero]
    · rw [h0 _ h', zero_mul, mul_zero]
  have hl0 : L 0 = 0 := hv 0 0 (by simpa using hz)
  have hl1 : L (0,1) = signedCount p y Q := by
    rw [he]
    apply sum_congr rfl
    intro I hi
    rw [add_zero]
    split
    next h => rw [h, h1, hz I (mem_powerset.mp hi) h, zero_add, one_mul]
    next h => rw [h0 _ h, zero_mul]
  obtain ⟨l, hl⟩ := diff_linear hL hl0
  let m := l.comp (LinearMap.inl (ZMod p) G (ZMod p))
  refine ⟨(-(signedCount p y Q)⁻¹) • m, ?_⟩
  intro g z h
  have ht : l (g,0) + z * signedCount p y Q = 0 := by
    rw [← hl1, ← hl, ← smul_eq_mul, ← map_smul, ← map_add, hl]
    simpa using hv g z h
  rw [LinearMap.smul_apply, smul_eq_mul, show m g = l (g,0) from rfl,
    eq_neg_of_add_eq_zero_left ht, neg_mul_neg, mul_left_comm, inv_mul_cancel₀ hn, mul_one]

theorem signedCount_line (Q : Finset ι) (a : ι → ZMod p)
    (ha : ∀ i ∈ Q, a i ≠ 0) (hc : Q.card = p-1) : signedCount p a Q ≠ 0 := by
  have he := top_choose (p := p) (fun i => (a i).val) (fun _ => 0) Q
    (p-1) 0 (p-1) 0 (by omega)
  simp only [choose_indicator (p := p) 1 (pow_one p).symm, Nat.cast_sum, ZMod.natCast_zmod_val,
    Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, map_zero, add_zero] at he
  have hcoef := coeff_prod_of_natDegree_le Q (fun i => C (a i) * X) 1
    (fun i _ => (natDegree_C_mul_le _ _).trans natDegree_X.le)
  simp only [mul_one, hc, coeff_C_mul, coeff_X_one] at hcoef
  rw [hcoef] at he
  unfold signedCount
  refine ne_of_eq_of_ne (Eq.trans (sum_congr rfl ?_) he) ?_
  · intro U hU; split_ifs <;> rfl
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (prod_ne_zero_iff.mpr ha)

end RankThree
