module

public import RankThree.LineModel
public import RankThree.CyclicCover
public import RankThree.CyclicPrimitive
public import RankThree.CyclicStep
import Mathlib.Tactic.Ring

/-! Every individual translation has small real increments, even though
the primitive was integrated along only one generator. -/
public section
namespace RankThree
open Finset
variable {ι : Type} [DecidableEq ι] {p e : ℕ} [Fact p.Prime] {M : ℤ}
  {a : ι → ZMod p} {c : ι → ZMod e} {S B C : Finset ι} {j : ι} {F : ZMod p → ZMod e}

theorem LineModel.lipschitz (m : LineModel S B C j a c M F)
    (hm : 0 ≤ M) (he : 100*M < e) (ha : ∀ i ∈ S, a i ≠ 0)
    (hB : B ⊆ S) (hC : C ⊆ S) (hBC : Disjoint B C)
    (hb : B.card = p-1) (hc : C.card = p-1) (hj : j ∈ S)
    (χ : ZMod p →+ ZMod e) (H : ZMod p → ℤ)
    (hH : ∀ t, (H t : ZMod e) = F t - χ t)
    (hstep : ∀ t, |H (t+a j) - H t| ≤ 4*M) :
    ∀ i ∈ S, ∀ t, |H (t+a i) - H t| ≤ 32*M := by
  intro i hi
  have hp := (Fact.out : p.Prime).two_le
  by_cases hiC : i ∈ C
  · obtain ⟨r, hr⟩ := cyclic_almost_cover a (C.erase i)
      (fun k h => ha k (hC (mem_erase.mp h).2)) (by rw [card_erase_of_mem hiC]; omega)
    apply cyclic_step hm he _ (ha j hj) H hstep (a i) (-r - a i) (c i - χ (a i))
    intro t ht
    obtain ⟨U, hu, hy⟩ := hr (-(t+a i)) (fun h => ht (by rw [← h]; ring))
    have huc := hu.trans (erase_subset _ _)
    have hdu := hBC.symm.mono_left huc
    obtain ⟨z, hz, ez⟩ := m.other U (huc.trans hC) hdu
    obtain ⟨w, hw, ew⟩ := m.other (insert i U) (insert_subset hi (huc.trans hC))
      (hBC.symm.mono_left (insert_subset hiC huc))
    have hn : i ∉ U := fun h => notMem_erase _ _ (hu h)
    rw [hy, neg_neg] at ez
    rw [sum_insert hn, sum_insert hn, hy, show -(a i + -(t+a i)) = t by ring] at ew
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

end RankThree
