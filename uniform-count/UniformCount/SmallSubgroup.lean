module

public import UniformCount.BoxPacking
public import UniformCount.CubeFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Quantitative small-subgroup estimates. The same D works for all
numbers of packets, all primes, and all sublists of the input. -/

public section
namespace UniformCount
open Finset
variable {I : Type} {n p k l D : ℕ} {η : ℝ}

theorem subgroup_packing_data (hp : p.Prime) (hn : n = p^k)
    (U : AddSubgroup (ZMod n × ZMod n × ZMod n)) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ n ∧ Nat.card U = a*(b*c) ∧
      ∀ (v : I → ZMod n × ZMod n × ZMod n) (S : Finset I), (∀ i ∈ S, v i ∈ U) →
        ∀ l : ℕ, 1 ≤ l → 2 * 10^114 * (a-1) + 1 + b + l*c ≤ S.card + 2*a → Packs v S l := by
  classical
  obtain ⟨a, b, c, ha, hab, hbc, hcn, ⟨e⟩⟩ := cube_factors hp hn U
  have hn' : 0 < n := hn ▸ pow_pos hp.pos k
  have hc := Nat.pos_of_dvd_of_pos hcn hn'
  have hb := Nat.pos_of_dvd_of_pos hbc hc
  refine ⟨a, b, c, ha, Nat.le_of_dvd hb hab, Nat.le_of_dvd hc hbc,
    Nat.le_of_dvd hn' hcn, ?_, ?_⟩
  · rw [← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_prod,
      Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]
  intro v S hmem l hl hS
  let w (i) : U := if h : v i ∈ U then ⟨v i, h⟩ else 0
  apply (box_packs ha hb hc hab hbc hl (fun i => e.symm (w i)) S hS).of_map
  intro t ht hz
  have he := congrArg (U.subtype.comp e.toAddMonoidHom) hz
  rw [map_sum, map_zero] at he
  refine (sum_congr rfl ?_).trans he
  intro i hi
  simp [w, hmem i (ht hi)]

theorem subgroup_scale (η : ℝ) (hη : 0 < η) :
    ∃ D : ℕ, (2 * 10^114 + 1 : ℝ) ≤ η * D := by
  obtain ⟨D, hD⟩ := exists_nat_gt ((2 * 10^114 + 1) / η)
  exact ⟨D, by rw [mul_comm η]; exact ((div_lt_iff₀ hη).mp hD).le⟩

private theorem scaled_size {a : ℕ} (hη : 0 < η)
    (hD : (2 * 10^114 + 1 : ℝ) ≤ η * D) (h : η * n < (2 * 10^114 + 1) * (a : ℝ)) :
    n < D*a := by
  have ht : (n : ℝ) < D * (a : ℝ) := by
    apply lt_of_mul_lt_mul_left _ hη.le
    rw [← mul_assoc]
    exact h.trans_le (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _))
  exact_mod_cast ht

/-- In contrapositive form, absence of l packets forces quadratic or cubic
growth of the ambient subgroup as soon as the mass passes l or l+1. -/
theorem subgroup_density (hp : p.Prime) (hn : n = p^k) (hη : 0 < η)
    (hD : (2 * 10^114 + 1 : ℝ) ≤ η * D)
    (U : AddSubgroup (ZMod n × ZMod n × ZMod n))
    (v : I → ZMod n × ZMod n × ZMod n) (S : Finset I)
    (hmem : ∀ i ∈ S, v i ∈ U) (hl : 1 ≤ l) (h : ¬ Packs v S l) :
    ((l + η) * n < (S.card : ℝ) → n^2 < D^2 * Nat.card U) ∧
    ((l + 1 + η) * n < (S.card : ℝ) → n^3 < D^3 * Nat.card U) := by
  obtain ⟨a,b,c,ha,hab,hbc,hcn,hu,hpack⟩ := subgroup_packing_data (I := I) hp hn U
  have hbad := mt (hpack v S hmem l hl) h
  have ht : S.card ≤ 2 * 10^114 * a + b + l*n := by
    have := Nat.mul_le_mul_left l hcn
    have := Nat.sub_le a 1
    omega
  have hr : (S.card : ℝ) ≤ 2 * 10^114 * (a : ℝ) + b + (l : ℝ)*n := by exact_mod_cast ht
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hbn' : (b : ℝ) ≤ n := by exact_mod_cast hbc.trans hcn
  rw [hu]
  constructor
  · intro hlen
    have hb := scaled_size (a := b) (n := n) hη hD (by linarith)
    have hsq : b^2 ≤ a*(b*c) := by
      rw [pow_two]
      exact (Nat.mul_le_mul_left b hbc).trans (Nat.le_mul_of_pos_left _ ha)
    exact (Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0)).trans_le
      (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hsq)
  · intro hlen
    have hsmall := scaled_size (a := a) (n := n) hη hD (by linarith)
    have hcu : a^3 ≤ a*(b*c) := by
      rw [pow_succ', pow_two]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hab (hab.trans hbc))
    exact (Nat.pow_lt_pow_left hsmall (by decide : 3 ≠ 0)).trans_le
      (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hcu)

end UniformCount
