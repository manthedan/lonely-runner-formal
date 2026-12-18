module

public import UniformCount.LatticeRound
public import UniformCount.FullRank
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Limits §6. Integral rounding and annihilation of all relations on a
fixed support, with no kernel basis supplied by the caller. -/

public section
namespace UniformCount.Columns
open Finset

variable {I J G V : Type} [Fintype I] [Fintype J] [AddCommGroup G] [AddCommGroup V]
  {m D n : ℕ}

theorem round_coset (y : I → J → ℤ) :
    ∃ R : ℕ, ∀ (d : ℕ), 0 < d → ∀ (z : I → ℤ) (t : I → ℝ),
      (∀ j, ∑ i, t i * y i j = (eval y z j : ℝ)) →
      ∃ k : I → ℤ, eval y k = 0 ∧ ∀ i, |((z+d • k) i : ℝ) - t i| ≤ (d:ℝ)*R := by
  obtain ⟨R,hr⟩ := round_fibre y
  refine ⟨R,?_⟩
  intro d hd z t ht
  let s (i) := (t i - z i)/d
  obtain ⟨k,hk,hb⟩ := hr 0 s (by
    intro j
    have h := ht j
    rw [eval_apply,Int.cast_sum] at h
    simp only [s,div_eq_mul_inv,mul_right_comm _ (↑d : ℝ)⁻¹,← sum_mul,sub_mul,sum_sub_distrib,h,Int.cast_mul,
      sub_self,ZeroMemClass.coe_zero,Pi.zero_apply,Int.cast_zero])
  refine ⟨k,hk,fun i => ?_⟩
  have hd' : (0:ℝ) < d := by positivity
  have he : ((z+d • k) i : ℝ) - t i = d*((k i : ℝ)-s i) := by
    simp only [Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,s]
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos hd']
  exact mul_le_mul_of_nonneg_left (hb i) hd'.le

omit [Fintype J] in
theorem eval_smul (c : I → G) (d : ℕ) (z : I → ℤ) :
    eval (fun i => d • c i) z = d • eval c z := by
  change (∑ i, z i • d • c i) = d • ∑ i, z i • c i
  rw [smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm ..

theorem full_fibre (y : I → J → ℤ) (hm : 1 ≤ m) (hD : 0 < D) :
    ∃ R : ℕ, ∀ (G V : Type) [AddCommGroup G] [AddCommGroup V]
      (g : I → G) (π : G →+ V) (A : Finset G), A.card < m →
      (∀ k, eval y k = 0 → D • π (eval g k) = 0) →
      ∀ (z : I → ℤ) (t : I → ℝ), π (eval g z) = 0 →
      (∀ j, ∑ i, t i * y i j = (eval y z j : ℝ)) →
      (∀ u : I → ℤ, (∀ i, |(u i : ℝ) - t i| ≤ R) → π (eval g u) = 0 → eval g u ∈ A) →
      eval g z ∈ A := by
  obtain ⟨C,hC⟩ := round_coset y
  obtain ⟨B,_,hB⟩ := generators y
  let d := (m-1).factorial * D
  have hd : 0 < d := Nat.mul_pos (Nat.factorial_pos _) hD
  refine ⟨d*C + m*D*B,?_⟩
  intro G V _ _ g π A hA hker z t hz ht ha
  obtain ⟨k,hk,hnear⟩ := hC d hd z t ht
  let u := z + d • k
  have hu : π (eval g u) = 0 := by
    unfold u d
    rw [map_add,map_nsmul,map_add,map_nsmul,hz,mul_smul,hker k hk,smul_zero,add_zero]
  have base : eval g u ∈ A := ha _ (fun i => (hnear i).trans (by push_cast; exact le_add_of_nonneg_right (by positivity))) hu
  have kill (w : I → ℤ) (hw : eval y w = 0) (hsize : weight w ≤ B) :
      eval (fun i => d • g i) w = 0 := by
    rw [eval_smul,show d = (m-1).factorial * D from rfl,mul_smul]
    apply progression_torsion hm A hA (eval g u)
    intro l hl
    rw [← map_nsmul,← map_nsmul,← map_add]
    apply ha
    · intro i
      have h : (w i).natAbs ≤ B :=
        (single_le_sum (f := fun i => (w i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hsize
      have h' : |(w i:ℝ)| ≤ B := by
        exact_mod_cast (show |w i| ≤ (B:ℤ) by rw [← Int.natCast_natAbs]; exact_mod_cast h)
      have hδ : |(l:ℝ)*(D:ℝ)*w i| ≤ (m:ℝ)*D*B := by
        rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ l*D)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity))
          h' (abs_nonneg _) (by positivity)
      have he : ((u + l • D • w) i : ℝ) - t i =
          ((u i:ℝ)-t i) + (l:ℝ)*D*w i := by
        simp only [Pi.add_apply,Pi.smul_apply]
        simp only [nsmul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
        ring
      rw [he]
      push_cast
      exact (abs_add_le ..).trans (add_le_add (hnear i) hδ)
    rw [map_add,map_add,hu,map_nsmul,map_nsmul,map_nsmul,map_nsmul,hker _ hw,smul_zero,zero_add]
  obtain ⟨f,hf⟩ := hB G (fun i => d • g i) kill
  obtain ⟨l,hl⟩ := restrict_columns y
  have he : eval l k = 0 := by
    apply Subtype.ext
    change (eval y).range.subtype (∑ i, k i • l i) = (0 : J → ℤ)
    rw [map_sum]
    refine (sum_congr rfl (g := fun i => k i • y i) ?_).trans hk
    intro i _
    rw [map_zsmul,AddSubgroup.subtype_apply,hl]
  have hv : d • eval g k = 0 := by
    rw [← eval_smul,← map_zero f,← he]
    change (∑ i, k i • d • g i) = f (∑ i, k i • l i)
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨hi,h⟩ := hf i
    rw [map_zsmul,show l i = ⟨_,hi⟩ from Subtype.ext (hl i),h]
  unfold u at base
  rwa [map_add,map_nsmul,hv,add_zero] at base

end UniformCount.Columns
