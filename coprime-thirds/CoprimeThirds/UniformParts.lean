module

public import Mathlib

/-! # Parts adapted to prime divisors

A dense subset of a cyclic group contains a dense part which is constant at
each small prime, and either constant or diffuse at every larger prime. The
maximization of a weighted cube of the size avoids any circular dependence
of the prime cutoff on the number of classes in a graph regularity lemma.
-/

@[expose] public section

namespace CoprimeThirds.Removal
open Finset

noncomputable def weight (p : ℕ) : ℝ := (p : ℝ) ^ (-(2/3 : ℝ))

lemma weight_nonneg (p : ℕ) : 0 ≤ weight p := Real.rpow_nonneg (by positivity) _

variable {m : ℕ} [NeZero m]

def Fixed (p : ℕ) (S : Finset (ZMod m)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x.val ≡ y.val [MOD p]

def Diffuse (p : ℕ) (S : Finset (ZMod m)) : Prop :=
  ∀ r : ℕ, (#{x ∈ S | x.val % p = r} : ℝ) ≤ weight p * #S

def Adapted (B : ℕ) (S : Finset (ZMod m)) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → Fixed p S ∨ (B < p ∧ Diffuse p S)

lemma fixed_bound {k : ℕ} {S : Finset (ZMod m)} (hk : k ∣ m) (hf : Fixed k S) :
    (k : ℝ) * #S ≤ m := by
  have hk0 := Nat.pos_of_dvd_of_pos hk (NeZero.pos _)
  have hi : Set.InjOn (fun x : ZMod m => x.val / k) (S : Set (ZMod m)) := by
    intro x hx y hy he
    apply ZMod.val_injective
    rw [← Nat.mod_add_div x.val k, ← Nat.mod_add_div y.val k, show x.val / k = y.val / k from he,
      show x.val % k = y.val % k from hf x hx y hy]
  have h : #S ≤ #(range (m/k)) := by
    apply card_le_card_of_injOn (fun x => x.val / k) _ hi
    intro x _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hk0).mpr (by
      rw [Nat.div_mul_cancel hk]
      exact x.val_lt))
  rw [card_range] at h
  exact_mod_cast (Nat.mul_le_mul_left k h).trans (Nat.mul_div_le m k)

lemma extract (B : ℕ) (a : ℝ) (ha : 0 < a)
    (T : Finset (ZMod m)) (ht : a * m ≤ #T) :
    ∃ S ⊆ T, (a / Nat.factorial B)^3 * m ≤ (#S : ℝ) ∧ Adapted B S := by
  classical
  let b := Nat.gcd m (Nat.factorial B)
  have hb := Nat.gcd_dvd_left m (Nat.factorial B)
  have hm := NeZero.pos m
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb hm
  have hbf : b ≤ Nat.factorial B :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.gcd_dvd_right ..)
  let t : ℝ := a / Nat.factorial B
  have ht0 : 0 < t := by unfold t; positivity
  have hi : #(range b) • (t * m) ≤ (#T : ℝ) := by
    rw [nsmul_eq_mul, card_range, ← mul_assoc]
    refine le_trans ?_ ht
    gcongr
    calc
      (b : ℝ) * t ≤ Nat.factorial B * t := by gcongr
      _ = a := by unfold t; field_simp
  obtain ⟨r,_,hr⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (fun (x : ZMod m) (_ : x ∈ T) => mem_range.mpr (Nat.mod_lt x.val hb0))
    (nonempty_range_iff.mpr hb0.ne') hi
  let U := T.filter fun x => x.val % b = r
  let C := (m.divisors ×ˢ T.powerset).filter fun q => b ∣ q.1 ∧ Fixed q.1 q.2
  have hu : (b,U) ∈ C := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hb, hm.ne'⟩,
      mem_powerset.mpr (filter_subset ..)⟩, dvd_refl _, ?_⟩
    intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  let score (q : ℕ × Finset (ZMod m)) : ℝ := (q.1 : ℝ)^2 * (#q.2 : ℝ)^3
  obtain ⟨⟨k,S⟩,hs,hmax⟩ := exists_max_image C score ⟨_, hu⟩
  obtain ⟨hks,hbk,hf⟩ := mem_filter.mp hs
  obtain ⟨hk,hsT⟩ := mem_product.mp hks
  have hkm : k ∣ m := (Nat.mem_divisors.mp hk).1
  have hk0 := Nat.pos_of_dvd_of_pos hkm hm
  refine ⟨S,mem_powerset.mp hsT,?_,?_⟩
  · have h : (t * m)^3 ≤ (m : ℝ)^2 * #S := calc
      _ ≤ (b : ℝ)^2 * (#U : ℝ)^3 := by
        refine le_trans ?_ (le_mul_of_one_le_left (by positivity : 0 ≤ (#U:ℝ)^3) (one_le_pow₀ (by exact_mod_cast hb0)))
        exact pow_le_pow_left₀ (by positivity) hr 3
      _ ≤ (k : ℝ)^2 * (#S : ℝ)^3 := hmax _ hu
      _ = ((k : ℝ) * #S)^2 * #S := by ring
      _ ≤ _ := by gcongr; exact fixed_bound hkm hf
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (m:ℝ)^2 by positivity)
    change (m:ℝ)^2 * (t^3 * m) ≤ _
    linarith
  intro p hp hpm
  by_cases hd : p ∣ k
  · exact Or.inl fun x hx y hy => (hf x hx y hy).of_dvd hd
  have hp0 := hp.pos
  refine Or.inr ⟨lt_of_not_ge (fun h => hd ((Nat.dvd_gcd hpm
    (Nat.dvd_factorial hp0 h)).trans hbk)), ?_⟩
  intro j
  let R := S.filter fun x => x.val % p = j
  have hc := hp.coprime_iff_not_dvd.mpr hd
  have hR : (p*k,R) ∈ C := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨hc.mul_dvd_of_dvd_of_dvd hpm hkm,hm.ne'⟩, mem_powerset.mpr
        ((filter_subset ..).trans (mem_powerset.mp hsT))⟩, dvd_mul_of_dvd_right hbk _, ?_⟩
    intro x hx y hy
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm,
        hf _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1⟩
  have hs' : ((p*k : ℕ) : ℝ)^2 * (#R : ℝ)^3 ≤ (k : ℝ)^2 * (#S : ℝ)^3 := hmax _ hR
  rw [Nat.cast_mul,mul_pow,mul_comm ((p:ℝ)^2),mul_assoc] at hs'
  have hh := le_of_mul_le_mul_left hs' (by positivity)
  have hw : weight p ^ 3 = ((p : ℝ)^2)⁻¹ := by
    rw [weight, ← Real.rpow_mul_natCast (by positivity)]
    norm_num [show -(2/3:ℝ) * 3 = -2 by norm_num, Real.rpow_neg (Nat.cast_nonneg _)]
  apply (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (weight_nonneg p) (by positivity))
    (by decide : 3 ≠ 0)).mp
  rw [mul_pow,hw,le_inv_mul_iff₀ (by positivity)]
  exact hh

end CoprimeThirds.Removal
