module

public import RankThree.PlaneLinearBlock
public import RankThree.CyclicCover

/-! Linear labels on a line. A common critical block determines the slope
at two prescribed indices. -/

public section
namespace RankThree
open Finset Module

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime]

/-- At least p+1 nonzero positions suffice for a common linear rule over the field. -/
theorem line_linear (S : Finset ι) (a : ι → ZMod p) (ha : ∀ i ∈ S, a i ≠ 0)
    (hs : p+1 ≤ S.card) (v : ι → ZMod p)
    (hz : ∀ I ⊆ S, ∑ i ∈ I, a i = 0 → ∑ i ∈ I, v i = 0) :
    ∃ l : ZMod p →ₗ[ZMod p] ZMod p, ∀ i ∈ S, v i = l (a i) := by
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < S.card by omega)
  refine ⟨(v j / a j) • LinearMap.id, ?_⟩
  intro i hi
  let P : Finset ι := {i,j}
  have hpc : P.card ≤ 2 := by simpa [P] using card_insert_le i ({j} : Finset ι)
  obtain ⟨Q, hQ, hc⟩ := exists_subset_card_eq (s := S \ P) (n := p-1)
    (by have := card_le_card_sdiff_add_card (s := S) (t := P); omega)
  have hS := hQ.trans sdiff_subset
  have hn := signedCount_line Q a (fun k hk => ha k (hS hk)) hc
  obtain ⟨l, hl⟩ := block_linear Q a v (by rw [finrank_self, one_mul, hc]) hn
    (fun I h => hz I (h.trans hS))
  have he (k : ι) (hk : k ∈ S) (hp : k ∈ P) : v k = a k * l 1 := by
    have he' : v k = l (a k) := by
      apply hl
      intro I hI hsum
      have hki : k ∉ I := fun h => (mem_sdiff.mp (hQ (hI h))).2 hp
      have hh := hz _ (insert_subset hk (hI.trans hS)) (by rw [sum_insert hki, add_comm, hsum])
      rwa [sum_insert hki, add_comm] at hh
    simpa [he', smul_eq_mul] using (map_smul l (a k) (1 : ZMod p))
  rw [he i hi (by simp [P]), he j hj (by simp [P]), LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, mul_div_cancel_left₀ _ (ha j hj), mul_comm]

end RankThree
