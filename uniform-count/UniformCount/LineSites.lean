module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Consecutive sites and complete cosets in dimension one (Limits §7).
The character can vary freely, including its order in the quotient. -/

public section
namespace UniformCount
open Finset

theorem interval_cosets {G : Type} [AddCommGroup G] [Finite G] (H : AddSubgroup G)
    (c : G) (A : Finset G) (h0 : 0 ∉ A) {a b : ℝ} {m : ℕ} (hlen : a+m < b)
    (ha : ∀ z : ℤ, a < z → z < b → ∀ x ∈ H, z • c + x ∈ A) :
    m * Nat.card H ≤ A.card := by
  let t := ⌊a⌋ + 1
  have hit (i : Fin m) (x : H) : (t • c + i.val • c) + (x : G) ∈ A := by
    rw [← natCast_zsmul c i.val, ← add_smul]
    apply ha _ _ _ _ x.property
    · unfold t
      push_cast
      linarith [Int.lt_floor_add_one a, Nat.cast_nonneg (α := ℝ) i.val]
    · have h : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
      unfold t
      push_cast
      linarith [Int.floor_le a]
  let q := QuotientAddGroup.mk' H
  let d := addOrderOf (q c)
  have hm : m < d := by
    by_contra! h
    have hd : 0 < (d : ℤ) := by exact_mod_cast addOrderOf_pos (q c)
    let r := (-t) % d
    have h₁ : 0 ≤ r := Int.emod_nonneg _ hd.ne'
    have h₂ : r < d := Int.emod_lt_of_pos _ hd
    let i : Fin m := ⟨r.toNat,by omega⟩
    have he : i.val • q c = -t • q c := by
      rw [← natCast_zsmul, show (i.val : ℤ) = r from Int.toNat_of_nonneg h₁]
      apply zsmul_eq_zsmul_iff_modEq.mpr
      exact Int.emod_emod _ _
    have hx : -(t • c + i.val • c) ∈ H := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change q _ = 0
      rw [map_neg, map_add, map_zsmul, map_nsmul, he, neg_zsmul, add_neg_cancel, neg_zero]
    exact h0 (by simpa using hit i ⟨_,hx⟩)
  let f : Fin m × H → A := fun y => ⟨_,hit y.1 y.2⟩
  have hf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hh : t • c + i.val • c + (x : G) = t • c + j.val • c + (y : G) :=
      congrArg (fun z : A => z.val) he
    have hz (u : H) : q u = 0 := (QuotientAddGroup.eq_zero_iff _).mpr u.property
    have hq := congrArg q hh
    simp only [map_add, map_nsmul, hz, add_zero, add_right_inj] at hq
    have hij : i = j := Fin.ext (nsmul_injOn_Iio_addOrderOf (x := q c)
      (i.isLt.trans hm) (j.isLt.trans hm) hq)
    subst j
    exact Prod.ext rfl (Subtype.ext (add_left_cancel hh))
  have h := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := A), Fintype.card_coe] at h

/-- The image of the open box contains an interval longer than m.
All counts can be kept strictly positive, including for negative columns. -/
theorem line_interval {I : Type} [Fintype I] (v : I → ℤ) (w : I → ℝ)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, 0 < w i) {m : ℕ} (hm : (m : ℝ) < ∑ i, w i) :
    ∃ a b : ℝ, a+m < b ∧ ∀ z : ℝ, a < z → z < b →
      ∃ t : I → ℝ, (∀ i, 0 < t i ∧ t i < w i) ∧ ∑ i, t i * (v i : ℝ) = z := by
  let l (i) := if v i < 0 then w i else 0
  let u (i) := if v i < 0 then 0 else w i
  let a := ∑ i, l i * (v i : ℝ)
  let b := ∑ i, u i * (v i : ℝ)
  have hlen : a+m < b := by
    rw [add_comm, ← lt_sub_iff_add_lt]
    unfold b a
    rw [← sum_sub_distrib]
    refine hm.trans_le (sum_le_sum fun i _ => ?_)
    unfold u l
    split
    next h =>
      have hi : (v i : ℝ) ≤ -1 := by exact_mod_cast (show v i ≤ -1 by omega)
      nlinarith [hw i]
    next h =>
      have hi : (1:ℝ) ≤ v i := by exact_mod_cast (show 1 ≤ v i by have := hv i; omega)
      nlinarith [hw i]
  refine ⟨a,b,hlen,?_⟩
  intro z hz hz'
  let p := (z-a)/(b-a)
  have hba : 0 < b-a := by linarith
  have hp : 0 < p := div_pos (by linarith) hba
  have hp' : p < 1 := (div_lt_one hba).mpr (by linarith)
  refine ⟨fun i => (1-p)*l i + p*u i, ?_, ?_⟩
  · intro i
    simp only [l,u]
    split <;> constructor <;> nlinarith [hw i]
  · simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    change (1-p)*a + p*b = z
    unfold p
    field_simp
    ring

/-- Supported cyclic selection in rank one, using an integral
representation of the primitive step on the available columns. -/
theorem supported_line {I G : Type} [Fintype I] [AddCommGroup G] [Finite G]
    (v : I → ℤ) (w : I → ℝ) (c : I → G)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, 0 < w i)
    (hgen : ∃ e : I → ℤ, ∑ i, e i * v i = 1)
    {m : ℕ} (hm : (m : ℝ) < ∑ i, w i)
    (A : Finset G) (h0 : 0 ∉ A)
    (ha : ∀ (t : I → ℝ) (z : I → ℤ), (∀ i, 0 < t i ∧ t i < w i) →
      ∑ i, t i * (v i : ℝ) = ↑(∑ i, z i * v i) → ∑ i, z i • c i ∈ A) :
    m ≤ A.card := by
  obtain ⟨a,b,hlen,h⟩ := line_interval v w hv hw hm
  obtain ⟨e,he⟩ := hgen
  have hcard := interval_cosets (⊥ : AddSubgroup G) (∑ i, e i • c i) A h0 hlen (by
    intro j hj hj' x hx
    obtain ⟨t,ht,hz⟩ := h j hj hj'
    rw [AddSubgroup.mem_bot.mp hx, add_zero, Finset.smul_sum]
    simp_rw [← mul_smul]
    apply ha t (fun i => j*e i) ht
    simp_rw [mul_assoc, ← mul_sum, he, mul_one]
    exact hz)
  simpa using hcard

end UniformCount
