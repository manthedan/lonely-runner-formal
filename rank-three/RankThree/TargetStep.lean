module

public import RankThree.TargetModel
public import RankThree.LineLift
import Mathlib.Tactic.Ring

/-! Bounded increments for a primitive on several target fibers.
Deleting one position of the complementary block costs at most one
missing residue among differences of targets and subset sums. -/

public section
namespace RankThree.TargetModel
open Finset
variable {ι : Type} [DecidableEq ι] {p e : ℕ} [Fact p.Prime] {M : ℤ}
    {a : ι → ZMod p} {c : ι → ZMod e} {S B C : Finset ι} {j : ι} {T : Finset (ZMod p)}
    {b F : ZMod p → ZMod e}

/-- The differences of defects at two subsets one position apart
control all but one increment, enough for the cyclic step estimate. -/
theorem lipschitz (m : TargetModel S B C j T a c b F M)
    (hm : 0 ≤ M) (he : 100*M < e) (ha : ∀ i ∈ S, a i ≠ 0)
    (hB : B ⊆ S) (hC : C ⊆ S) (hBC : Disjoint B C)
    (hb : B.card = p-1) (hc : p ≤ C.card + T.card) (hj : j ∈ S) (hne : T.Nonempty)
    (χ : ZMod p →+ ZMod e) (H : ZMod p → ℤ)
    (hH : ∀ t, (H t : ZMod e) = F t - χ t)
    (hstep : ∀ t, |H (t+a j) - H t| ≤ 4*M) :
    ∀ i ∈ S, ∀ t, |H (t+a i) - H t| ≤ 32*M := by
  intro i hi
  have hp := (Fact.out : p.Prime).two_le
  by_cases hiC : i ∈ C
  · obtain ⟨r, hr⟩ := target_almost_cover a (C.erase i)
      (fun k h => ha k (hC (mem_erase.mp h).2)) T (by rw [card_erase_of_mem hiC]; omega) hne
    apply cyclic_step hm he _ (ha j hj) H hstep (a i) (r - a i) (c i - χ (a i))
    intro t ht
    obtain ⟨U, hu, u, hut, hy⟩ := hr (t+a i) (fun h => ht (eq_sub_iff_add_eq.mpr h))
    have huc := hu.trans (erase_subset _ _)
    have hdu := hBC.symm.mono_left huc
    obtain ⟨z, hz, ez⟩ := m.other U (huc.trans hC) hdu u hut
    obtain ⟨w, hw, ew⟩ := m.other (insert i U) (insert_subset hi (huc.trans hC))
      (hBC.symm.mono_left (insert_subset hiC huc)) u hut
    have hn : i ∉ U := fun h => notMem_erase _ _ (hu h)
    rw [hy] at ez
    rw [sum_insert hn, sum_insert hn, add_comm (a i), ← sub_sub, hy, add_sub_cancel_right] at ew
    refine ⟨z - w, (abs_sub _ _).trans (by omega), ?_⟩
    rw [Int.cast_sub, ez, ew, Int.cast_sub, hH, hH, map_add]
    ring
  · obtain ⟨r, hr⟩ := cyclic_almost_cover a (B.erase i)
      (fun k h => ha k (hB (mem_erase.mp h).2))
      (by by_cases hiB : i ∈ B; rw [card_erase_of_mem hiB]; omega; rw [erase_eq_of_notMem hiB]; omega)
    apply cyclic_step hm he _ (ha j hj) H hstep (a i) r (c i - χ (a i))
    intro t ht
    obtain ⟨U, hu, hy⟩ := hr t ht
    have hub := hu.trans (erase_subset _ _)
    have hdu := hBC.mono_left hub
    obtain ⟨z, hz, ez⟩ := m.approx U (hub.trans hB) hdu
    obtain ⟨w, hw, ew⟩ := m.approx (insert i U) (insert_subset hi (hub.trans hB))
      (disjoint_insert_left.mpr ⟨hiC, hdu⟩)
    have hn : i ∉ U := fun h => notMem_erase _ _ (hu h)
    rw [hy] at ez
    rw [sum_insert hn, sum_insert hn, hy, add_comm (a i)] at ew
    refine ⟨z - w, (abs_sub _ _).trans (by omega), ?_⟩
    rw [Int.cast_sub, ez, ew, Int.cast_sub, hH, hH, map_add]
    ring

omit [DecidableEq ι] in
/-- Normalize the complementary estimate by subtracting the empty subset.
This cancels the arbitrary offset attached to each target. -/
theorem reflected (m : TargetModel S B C j T a c b F M)
    (U : Finset ι) (hu : U ⊆ S) (hd : Disjoint U B) (t : ZMod p) (ht : t ∈ T) :
    ∃ z : ℤ, |z| ≤ 2*M ∧ (z : ZMod e) =
      (∑ i ∈ U, c i) - (F t - F (t - ∑ i ∈ U, a i)) := by
  obtain ⟨z, hz, ez⟩ := m.other U hu hd t ht
  obtain ⟨w, hw, ew⟩ := m.other ∅ (empty_subset _) (by simp) t ht
  simp only [sum_empty, zero_add, sub_zero] at ew
  refine ⟨z-w, (abs_sub _ _).trans (by omega), ?_⟩
  rw [Int.cast_sub, ez, ew]
  ring

end RankThree.TargetModel
