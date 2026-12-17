module

public import CoprimeThirds.LocalRemovalGraph

/-! # Uniform removal inside three residue classes
The graph has exactly three times the size of one class. Its explicit
triangles are edge-disjoint and every triangle yields a solution, so
triangle removal bounds the size of the matching uniformly in both
the group order and the modulus.
-/

@[expose] public section
namespace CoprimeThirds.Rank
open Finset SimpleGraph TripartiteFromTriangles
open scoped Pointwise

namespace Local

lemma matching_bound {n m : ℕ} [NeZero n] [NeZero m] {hd : m ∣ n} {i j : ZMod m}
    {A : Finset (ZMod n)} {M : Finset (ZMod n × ZMod n)}
    (hM : M ⊆ solutions (fiber A hd i) (fiber A hd j) (fiber A hd (i+j)))
    (hm : Matching M) {ε : ℝ} (he : 0 < ε)
    (hs : (#(solutions (fiber A hd i) (fiber A hd j) (fiber A hd (i+j))) : ℝ) ≤
      triangleRemovalBound (ε/9) * ((n/m : ℕ) : ℝ)^2) :
    (#M : ℝ) ≤ ε * ((n/m : ℕ) : ℝ) := by
  by_contra! h
  let N : ℝ := (n/m : ℕ)
  have hN : 0 < N := divisor_pos hd
  have ht := explicit hd i j hm
  have hfar : (graph (indices hd i j M)).FarFromTriangleFree (ε/9) := by
    apply farFromTriangleFree
    rw [indices_card hM,vertex_card,vertex_card,vertex_card]
    push_cast
    change ε / 9 * (N+N+N)^2 ≤ N * (#M:ℝ)
    linarith only [mul_lt_mul_of_pos_left h hN]
  have ht' := hfar.le_card_cliqueFinset
  have hu := ht'.trans (Nat.cast_le.mpr (triangle_bound hM))
  simp only [Fintype.card_sum,vertex_card,Nat.cast_add,Nat.cast_mul] at hu
  have hh := mul_le_mul_of_nonneg_left hs hN.le
  have hδ : 0 < triangleRemovalBound (ε/9) := triangleRemovalBound_pos (by positivity)
  linarith only [hu,hh,mul_pos hδ (pow_pos hN 3)]

end Local

/-- Few solutions inside one triple of fibers permit deletions of at
most ε times a fiber size in each set, leaving no solution. -/
theorem local_removal (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n m : ℕ) [NeZero n] [NeZero m] (hd : m ∣ n)
      (A : Finset (ZMod n)) (i j : ZMod m),
      let X := fiber A hd i
      let Y := fiber A hd j
      let Z := fiber A hd (i+j)
      let N : ℝ := ↑(n/m : ℕ)
      (#((X ×ˢ Y).filter (fun t => t.1 + t.2 ∈ Z)) : ℝ) ≤ δ * N^2 →
        ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ Z' ⊆ Z, Disjoint (X'+Y') Z' ∧
          (#X : ℝ) ≤ #X'+ε*N ∧ (#Y : ℝ) ≤ #Y'+ε*N ∧ (#Z : ℝ) ≤ #Z'+ε*N := by
  refine ⟨triangleRemovalBound (ε/9),triangleRemovalBound_pos (by positivity),?_⟩
  intro n m _ _ hd A i j X Y Z N hs
  obtain ⟨M,hM,hm,hdis⟩ := Local.matching_cover X Y Z
  have hsize := Local.matching_bound hM hm he hs
  exact ⟨_,sdiff_subset,_,sdiff_subset,_,sdiff_subset,hdis,
    Local.delete_bound X _ hsize,Local.delete_bound Y _ hsize,Local.delete_bound Z _ hsize⟩

end CoprimeThirds.Rank
