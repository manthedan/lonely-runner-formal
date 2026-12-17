module

public import RankThree.Cocycle
public import RankThree.SplitCancel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Factorization across a long line. -/
public section
namespace RankThree
open Finset
variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] {p e : ℕ}
  [Fact p.Prime] [Module (ZMod p) G] {M : ℤ}

theorem factor_weights (W V : Submodule (ZMod p) G)
    (hwv : W ≤ V) (S T : Finset ι) (hd : Disjoint S T)
    (y : ι → G) (hy : ∀ i ∈ S, y i ∈ V)
    (cover : ∀ g ∈ V, ∃ U ⊆ S, (∑ i ∈ U, y i) + g ∈ W)
    (he : 14*M < e)
    (c : ι → ZMod e) (f : Finset ι → ℤ)
    (hc : ∀ J ⊆ S ∪ T, ∑ i ∈ J, y i ∈ W →
      |f J| ≤ M ∧ (f J : ZMod e) = ∑ i ∈ J, c i)
    (χ : G →+ ZMod e) (hw : ∀ g ∈ W, χ g = 0)
    (x : ι → ℤ) (hx : ∀ i ∈ S, (x i : ZMod e) = c i - χ (y i))
    (hb : ∀ I ⊆ S, |∑ i ∈ I, x i| ≤ 6*M) :
    ∃ g : Finset ι → ℤ, (∀ J ⊆ T, ∑ i ∈ J, y i ∈ V →
      |g J| ≤ 7*M ∧ (g J : ZMod e) = ∑ i ∈ J, (c i - χ (y i))) ∧
      ∀ I ⊆ S, ∀ J ⊆ T, ∑ i ∈ I ∪ J, y i ∈ W → f (I ∪ J) = (∑ i ∈ I, x i) + g J := by
  have aux (I : Finset ι) (hi : I ⊆ S) (J : Finset ι) (hj : J ⊆ T)
      (hz : ∑ i ∈ I ∪ J, y i ∈ W) : |f (I ∪ J) - ∑ i ∈ I, x i| ≤ 7*M ∧
      ((f (I ∪ J) - ∑ i ∈ I, x i : ℤ) : ZMod e) = ∑ i ∈ J, (c i - χ (y i)) := by
    obtain ⟨hf, ef⟩ := hc _ (union_subset_union hi hj) hz
    refine ⟨(abs_sub _ _).trans (by have := hb I hi; omega), ?_⟩
    have ez := hw _ hz
    rw [sum_union (hd.mono hi hj), map_add] at ez
    rw [Int.cast_sub, Int.cast_sum, sum_congr rfl (fun i h => hx i (hi h)), ef,
      sum_union (hd.mono hi hj), sum_sub_distrib, sum_sub_distrib, ← map_sum, ← map_sum,
      eq_neg_of_add_eq_zero_left ez]
    ring
  have ex (J : Finset ι) : ∃ z : ℤ, J ⊆ T → ∑ i ∈ J, y i ∈ V →
      |z| ≤ 7*M ∧ (z : ZMod e) = ∑ i ∈ J, (c i - χ (y i)) := by
    by_cases h : ∑ i ∈ J, y i ∈ V
    · obtain ⟨I, hi, hz⟩ := cover _ h
      exact ⟨_, fun hj _ => aux I hi J hj (by rwa [sum_union (hd.mono hi hj)])⟩
    exact ⟨0, fun _ hh => (h hh).elim⟩
  choose g hg using ex
  refine ⟨g, hg, ?_⟩
  intro I hi J hj hz
  have hv := hwv hz
  rw [sum_union (hd.mono hi hj)] at hv
  have hh : ∑ i ∈ I, y i ∈ V := V.sum_mem fun i h => hy i (hi h)
  obtain ⟨hb, eb⟩ := hg J hj (by simpa using V.sub_mem hv hh)
  obtain ⟨ha, ea⟩ := aux I hi J hj hz
  rw [add_comm, ← sub_eq_iff_eq_add]
  exact small_unique (by omega) ha hb (ea.trans eb.symm)

end RankThree
