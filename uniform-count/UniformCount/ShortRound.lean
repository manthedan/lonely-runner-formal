module

public import UniformCount.BoundedSelection
public import UniformCount.FullTransfer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Round a single cheap site in the projected group. A multiple of
the relation lattice corrects the counts without changing the sum.
The upper bound on the total number of selected positions is retained. -/

public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {D : ℕ} {ε : ℝ}

theorem short_round [Nonempty I] (y : I → XYZ) (w t : I → ℝ) (z : I → ℤ)
    (hD : 0 < D) (ht : ∀ i, 0 < t i ∧ t i < w i)
    (he : ∀ j, ∑ i, t i * y i j = (eval y z j:ℝ)) (hc : ∑ i, t i < 1+ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P V W : Type) [DecidableEq P] [AddCommGroup V] [AddCommGroup W]
      (a : P → V) (g : I → V), (∀ v : V, n • v = 0) →
      ∀ C : I → Finset P, Pairwise (Function.onFun Disjoint C) →
      (∀ i, (n:ℝ)*w i ≤ (C i).card) → (∀ i, ∀ p ∈ C i, a p = g i) →
      ∀ (F : V →+ W) (l : XYZ →+ W), (∀ v ∈ F.ker, D • v = 0) →
      (∀ i, F (g i) = l (y i)) →
      ∃ T ⊆ univ.biUnion C, T.Nonempty ∧ ∑ p ∈ T, a p = 0 ∧ (T.card:ℝ) < (1+ε)*n := by
  classical
  obtain ⟨R,hR⟩ := round_coset y
  let r := (D:ℝ)*R
  let d (i) := min (t i) (w i-t i)
  let M (i) := ⌈r/d i⌉₊
  obtain ⟨K,hK⟩ := exists_nat_gt (Fintype.card I*r / (1+ε - ∑ i, t i))
  refine ⟨K+univ.sup M+1,?_⟩
  intro n hn P V W _ _ _ a g hv C hd hw hg F l hF hl
  obtain ⟨k,hk,hnear⟩ := hR D hD (n • z) (fun i => n*t i) (by
    intro j
    rw [map_nsmul]; simp only [mul_assoc,← mul_sum,he,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,
      Int.cast_natCast])
  let u := n • z + D • k
  have hsum : eval g u = 0 := by
    have hmem : eval g k ∈ F.ker := by
      rw [AddMonoidHom.mem_ker]
      have h : F (eval g k) = l (eval y k) := by
        change F (∑ i, k i • g i) = l (∑ i, k i • y i)
        simp only [map_sum,map_zsmul,hl]
      rw [h,hk,map_zero]
    unfold u; rw [map_add,map_nsmul,map_nsmul,hv,hF _ hmem,zero_add]
  have bound (i) : 0 < u i ∧ u i ≤ (C i).card := by
    have hl : M i < n := (le_sup (f := M) (mem_univ i)).trans_lt (by omega)
    have hs : r < n*d i := (div_lt_iff₀ (lt_min (ht i).1 (sub_pos.mpr (ht i).2) : 0 < d i)).mp
      ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hl))
    have h1 := hs.trans_le (mul_le_mul_of_nonneg_left (min_le_left ..) (Nat.cast_nonneg n))
    have h2 := hs.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) (Nat.cast_nonneg n))
    have h : |(u i:ℝ) - n*t i| ≤ r := hnear i
    exact ⟨by exact_mod_cast (show (0:ℝ) < u i by linarith [(abs_le.mp h).1]),
      by exact_mod_cast (show (u i:ℝ) ≤ (C i).card by linarith [(abs_le.mp h).2,hw i])⟩
  obtain ⟨E,_,hs,hn',he'⟩ := allocate C hd (fun (_ : Unit) i => (u i).toNat)
    (fun i => by simp; have := bound i; omega)
  have val (i) : ((u i).toNat:ℤ) = u i := Int.toNat_of_nonneg (bound i).1.le
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨E (),hs (),hn' () ⟨i,by have := bound i; omega⟩,?_,?_⟩
  · rw [he' a g hg ()]
    exact (sum_congr rfl (fun i _ => show (u i).toNat • g i = u i • g i by
      rw [← natCast_zsmul,val])).trans hsum
  have size : ((E ()).card:ℝ) = ∑ i, (u i:ℝ) := by
    have h := he' (fun _ => (1:ℤ)) (fun _ => 1) (by simp) ()
    exact_mod_cast (show ((E ()).card:ℤ) = ∑ i, u i by simpa [nsmul_eq_mul,val] using h)
  have hle := sum_le_sum (s := univ) fun i _ =>
    (show (u i:ℝ) ≤ n*t i + r from by have h : |(u i:ℝ) - n*t i| ≤ r := hnear i; linarith [(abs_le.mp h).2])
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hle
  rw [size]
  linarith [(div_lt_iff₀ (sub_pos.mpr hc)).mp (hK.trans_le (Nat.cast_le.mpr (by omega : K ≤ n)))]

end UniformCount.Columns
