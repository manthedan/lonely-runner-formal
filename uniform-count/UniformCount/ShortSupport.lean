module

public import UniformCount.SelectionReduction
public import UniformCount.PlanePacking
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A prime may be chosen after fixing the columns, so a short zero
in the reduction lifts on its own support. In particular a plane in a
minimal failure has mass at most three and a line at most one. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}

def CheapSupport (y : I → XYZ) (w : I → ℝ) :=
  ∃ t z, Witness y w t z ∧ (∑ i, t i) ≤ 1

theorem CheapSupport.extend [DecidableEq I] (S : Finset I)
    (h : CheapSupport (fun i : S => y i) (fun i => w i)) : CheapSupport y w := by
  obtain ⟨t,z,hz,hc⟩ := h
  let a i := if hi : i ∈ S then t ⟨i,hi⟩ else 0
  let b i := if hi : i ∈ S then z ⟨i,hi⟩ else 0
  have ha (i : S) : a i = t i := by simp [a]
  have hb (i : S) : b i = z i := by simp [b]
  have sum : ∑ i, a i = ∑ i, t i := by
    rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [a,hi]),← sum_coe_sort]
    simp only [ha]
  refine ⟨a,b,⟨fun i => ?_,hz.2.1.trans_eq sum.symm,fun j => ?_⟩,sum.le.trans hc⟩
  · by_cases h : i ∈ S
    · simpa [a,b,h] using hz.1 ⟨i,h⟩
    simp [a,b,h]
  rw [eval_apply,← sum_subset (subset_univ S) (fun i _ hi => by simp [a,hi]),
    ← sum_subset (s₁ := S) (s₂ := univ) (f := fun i => b i*y i j) (subset_univ _)
      (fun i _ hi => by simp [b,hi]),← sum_coe_sort S (fun i => a i * (y i j:ℝ)),← sum_coe_sort S (fun i => b i * y i j)]
  simp only [ha,hb]; rw [hz.2.2,eval_apply]

theorem cheap_from_prime (y : I → XYZ) (w : I → ℝ) (d B : ℕ)
    (hm : (d:ℝ) < ∑ i, w i)
    (h : ∀ p : ℕ, p.Prime → B < p → ∀ (J : Type) [Fintype J] (f : J → I),
      d*p ≤ Fintype.card J → ∃ T : Finset J, T.Nonempty ∧ T.card ≤ p ∧
        ∀ j, ∑ i ∈ T, (y (f i) j : ZMod p) = 0) : CheapSupport y w := by
  classical
  obtain ⟨M,hM⟩ := saturation_cutoff y w
  obtain ⟨N,hN⟩ := exists_nat_gt (Fintype.card I / ((∑ i, w i) - d))
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (M+N+B+1)
  have hpp : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
  let k (i : I) := ⌈(p:ℝ)*w i⌉₊ - 1
  let J := Σ i, Fin (k i)
  have length : d*p ≤ Fintype.card J := by
    have hlen (i : I) : (p:ℝ)*w i ≤ k i + (1:ℝ) := by
      apply (Nat.le_ceil _).trans
      exact_mod_cast (show ⌈(p:ℝ)*w i⌉₊ ≤ k i+1 by unfold k; omega)
    have hsum := sum_le_sum (s := univ) fun i _ => hlen i
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hsum
    have hlarge := (div_lt_iff₀ (sub_pos.mpr hm)).mp
      (hN.trans_le (Nat.cast_le.mpr (show N ≤ p by omega)))
    simp only [J,Fintype.card_sigma,Fintype.card_fin]
    exact_mod_cast (show (d:ℝ)*p ≤ ∑ i, (k i:ℝ) by linarith)
  obtain ⟨T,hT,hc,he⟩ := h p hpr (by omega) J Sigma.fst length
  let S := T.image Sigma.fst
  obtain ⟨u,hu,hs,hv⟩ := copy_sum y k T
  let v (i : S) := y i
  have div (j) : (p:ℤ) ∣ eval v (fun i => (u i:ℤ)) j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    rw [hv,Finset.sum_apply,Int.cast_sum]; exact he j
  choose x hx using div
  let t (i : S) := (u i:ℝ)/p
  have ht (i : S) : 0 < t i ∧ t i < w i := by
    have hl : u i+1 ≤ ⌈(p:ℝ)*w i⌉₊ := by have := hu i; unfold k at this; omega
    refine ⟨div_pos (Nat.cast_pos.mpr (hu i).1) hpp,(div_lt_iff₀ hpp).mpr ?_⟩
    rw [mul_comm]
    exact lt_of_not_ge fun h => by have := Nat.ceil_le.mpr h; omega
  have ht' (j) : ∑ i : S, t i * v i j = (x j:ℝ) := by
    have eq := hx j
    rw [eval_apply] at eq
    have h' : ∑ i : S, (u i:ℝ) * v i j = (p:ℝ)*x j := by exact_mod_cast eq
    simp only [t,div_mul_eq_mul_div,← sum_div,h']; field_simp
  obtain ⟨z,hz⟩ := hM p (by omega) hpr S x t ht ht'
    ⟨_,funext fun j => by rw [Pi.smul_apply,nsmul_eq_mul]; exact hx j⟩
  have hne : (univ : Finset S).Nonempty := univ_nonempty_iff.mpr (hT.image _).to_subtype
  apply CheapSupport.extend S
  refine ⟨t,z,⟨fun i => ⟨(ht i).1.le,fun _ => (ht i).2,fun h => ((ht i).1.ne' h).elim⟩,
    sum_pos (fun i _ => (ht i).1) hne,fun j => by rw [hz]; exact ht' j⟩,?_⟩
  unfold t; rw [← sum_div,div_le_one hpp,← Nat.cast_sum,hs]; exact_mod_cast hc

end UniformCount.Columns
