module

public import RankThree.CyclicCover
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Field.ZMod

/-! A line in a plane gives a one-dimensional quotient. A separating
functional lets us apply cyclic subset-sum coverage in ambient coordinates. -/

public section
namespace RankThree
open Finset Module

variable {G : Type} [AddCommGroup G] [Fintype G] {p : ℕ} [Fact p.Prime]
  [Module (ZMod p) G]

/-- A linear form on the ambient space whose kernel cuts V in W. -/
theorem flag_form (W V : Submodule (ZMod p) G)
    (hw : finrank (ZMod p) W = 1) (hv : finrank (ZMod p) V = 2) (h : W ≤ V) :
    ∃ l : G →ₗ[ZMod p] ZMod p, ∀ v ∈ V, l v = 0 ↔ v ∈ W := by
  have hlt : W < V := lt_of_le_of_ne h (by rintro rfl; omega)
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_lt hlt
  obtain ⟨l, hl, hl'⟩ := Submodule.exists_le_ker_of_notMem hx'
  have hi : V ⊓ l.ker < V := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hm : x ∈ V ⊓ l.ker := heq.symm ▸ hx
    exact hl (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hm).2)
  have hd := Submodule.finrank_lt_finrank_of_lt hi
  have heq : W = V ⊓ l.ker := Submodule.eq_of_le_of_finrank_le (le_inf h hl') (by omega)
  refine ⟨l, fun v hv' => ?_⟩
  rw [heq, Submodule.mem_inf, LinearMap.mem_ker, and_iff_right hv']

/-- The nonzero classes in V/W contribute all quotient sums. -/
theorem flag_cover (W V : Submodule (ZMod p) G)
    (hw : finrank (ZMod p) W = 1) (hv : finrank (ZMod p) V = 2) (h : W ≤ V)
    {ι : Type} (S : Finset ι) (y : ι → G)
    (hy : ∀ i ∈ S, y i ∈ V ∧ y i ∉ W) (hs : p-1 ≤ S.card) (g : G) (hg : g ∈ V) :
    ∃ U ⊆ S, (∑ i ∈ U, y i) + g ∈ W := by
  obtain ⟨l, hl⟩ := flag_form W V hw hv h
  have hn (i : ι) (hi : i ∈ S) : l (y i) ≠ 0 :=
    mt (hl _ (hy i hi).1).mp (hy i hi).2
  obtain ⟨U, hu, he⟩ := cyclic_cover (fun i => l (y i)) S hn hs (-(l g))
  have hy' : (∑ i ∈ U, y i) ∈ V := V.sum_mem fun i hi => (hy i (hu hi)).1
  refine ⟨U, hu, (hl _ (V.add_mem hy' hg)).mp ?_⟩
  rw [map_add, map_sum, he, neg_add_cancel]

end RankThree
