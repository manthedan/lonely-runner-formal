module

public import CoprimeThirds.Classification
public import CoprimeThirds.CountCoverSparse
public import CoprimeThirds.OutlierWeight
public import CoprimeThirds.Progression
public import CoprimeThirds.Sieve

/-! # Exact containment for nearly extremal sets of missing sizes

Use the progression attached to each outlier to compare its local
weight with the number of missing points of the model. Stability makes
the quadratic bound from the inverse moment effective.
-/

@[expose] public section
namespace CoprimeThirds.CoverLower
open Filter Finset

lemma restricted_weight {n L : ℕ} [NeZero n] {S A : Finset (ZMod n)}
    (ho : Odd n) (hL : 0 < L) (hS : Testing S L) (hr : Restricted A)
    (hz : 0 ∉ A) (ha : Symmetric A) (hm : #S ≤ #A + 1)
    (hc : (outlierCost n:ℝ) ≤ (n:ℝ)^(1/3:ℝ)) :
    ∀ x ∈ A \ S, weightX n x.val ≤
      2060 * (L:ℝ) * ((#(A \ S):ℝ)/n + (n:ℝ)^(-(2/3:ℝ))) := by
  apply both_halves ho hz ha hS.1
  intro x hx hxn hax hout
  obtain ⟨a,ha,hy⟩ := hS.2 x hx hxn hout
  apply test_weight hL hxn hc hm
  apply (progression_lower (N := n-x) hL hx hxn ha).trans
  apply add_le_add_left
  suffices #((range (n-x)).filter fun y => y%L = a%L ∧ (n.gcd x).Coprime y ∧
      ¬ ((n-x)/(n.gcd x)) ∣ y) ≤ 2 * #(S \ A) + outlierCost n by exact_mod_cast this
  apply hr.outlier_interval hx hxn hax
  intro y h
  obtain ⟨hle,he,hc,hl⟩ := mem_filter.mp h
  have hlt := mem_range.mp hle
  exact ⟨hlt,(hy y hlt he).1,(hy y hlt he).2,hc.symm,hl⟩

theorem containment (classification : PrimitiveTypes) (K L : ℕ) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Odd n → 3 ∣ n → relevant n K →
      (∀ S : Finset (ZMod n), Listed S → Testing S L) →
      ∀ C : Finset (Subgroup (alternatingGroup (Fin n))), NormalCover C →
        bound n ≤ #(missed C) + 1 → ∃ S : Finset (ZMod n), Listed S ∧ missed C ⊆ S := by
  obtain ⟨c,hc,habs⟩ := weightX_absorption (2060 * (L:ℝ))
  obtain ⟨δ,hδ,hs⟩ := stability (c/2) (by positivity) K
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  filter_upwards [habs,eventually_gt_atTop 36,eventually_ge_atTop k,
    eventually_sqrt_cost δ hδ,eventually_outlierCost_le 3 (by decide)] with n hE hn hnk ht hcost
  intro inst ho hd hk' htest C hC hsize
  have hn' : (0:ℝ) < n := by exact_mod_cast ho.pos
  have hsparse : (#(triples (missed C)) : ℝ) ≤ δ * n^2 :=
    le_trans (by exact_mod_cast sparse_count classification hn ho hC) ht
  have hnear : (bound n : ℝ) ≤ #(missed C) + δ * n := by
    have h1 : (1:ℝ) ≤ δ*n := by
      rw [mul_comm]
      exact (div_le_iff₀ hδ).mp (hk.le.trans (Nat.cast_le.mpr hnk))
    exact le_trans (by exact_mod_cast hsize) (add_le_add_right h1 _)
  obtain ⟨S,hS,hclose⟩ := (hs n (by omega) ho hd _ hsparse).2 hk' hnear
  refine ⟨S,hS,sdiff_eq_empty_iff_subset.mp (hE (missed C \ S) ?_ ?_)⟩
  · rw [div_lt_iff₀ hn']
    linarith only [hclose,mul_pos hc hn',Nat.cast_nonneg (α := ℝ) (#(S \ missed C))]
  · apply restricted_weight ho hL (htest _ hS) (restricted_missed classification hn ho hC)
      (zero_not_mem C) (symmetric C) ((listed_odd ho hd hS).2.le.trans hsize)
    norm_num at hcost
    exact hcost

end CoprimeThirds.CoverLower
