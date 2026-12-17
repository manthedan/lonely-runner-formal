module

public import CoprimeThirds.LocalRemovalMatching

/-! # A tripartite graph on three cosets
A matched solution (x,y) generates triangles (t,t+x,t+x+y) as t
ranges over the kernel. An arbitrary graph triangle still determines
a solution from its three edge differences.
-/

@[expose] public section
namespace CoprimeThirds.Rank.Local
open Finset SimpleGraph TripartiteFromTriangles

variable {n m : ℕ} [NeZero n] [NeZero m] {hd : m ∣ n} {i j : ZMod m}
    {A : Finset (ZMod n)} {M : Finset (ZMod n × ZMod n)}

abbrev Vertex (hd : m ∣ n) (i : ZMod m) :=
  {x : ZMod n // ZMod.castHom hd (ZMod m) x = i}

lemma vertex_card (hd : m ∣ n) (i : ZMod m) : Fintype.card (Vertex hd i) = n/m := by
  unfold Vertex
  rw [Fintype.card_subtype]
  exact card_cast_fiber hd i

def indices (hd : m ∣ n) (i j : ZMod m) (M : Finset (ZMod n × ZMod n)) :
    Finset (Vertex hd 0 × Vertex hd i × Vertex hd (i+j)) :=
  univ.filter fun t => (t.2.1.val - t.1.val,t.2.2.val - t.2.1.val) ∈ M

omit [NeZero m] in
lemma mem_indices {a : Vertex hd 0} {b : Vertex hd i} {c : Vertex hd (i+j)} :
    (a,b,c) ∈ indices hd i j M ↔ (b.val - a.val,c.val - b.val) ∈ M := by
  simp [indices]

lemma indices_card (hM : M ⊆ solutions (fiber A hd i) (fiber A hd j) (fiber A hd (i+j))) :
    #(indices hd i j M) = n/m * #M := by
  rw [← vertex_card hd 0,← card_univ,← card_product]
  apply card_bij (fun t _ => (t.1,t.2.1.val - t.1.val,t.2.2.val - t.2.1.val))
  · rintro ⟨a,b,c⟩ ht
    exact mem_product.mpr ⟨mem_univ _,mem_indices.mp ht⟩
  · rintro ⟨a,b,c⟩ _ ⟨a',b',c'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,hb,hc⟩ := h
    obtain rfl : b = b' := Subtype.ext (sub_left_inj.mp hb)
    obtain rfl : c = c' := Subtype.ext (sub_left_inj.mp hc)
    rfl
  · rintro ⟨a,x,y⟩ ht
    have hxy : (x,y) ∈ M := (mem_product.mp ht).2
    obtain ⟨⟨hx,hy⟩,_⟩ := solution_iff.mp (hM hxy)
    have hxi : ZMod.castHom hd (ZMod m) x = i := (mem_filter.mp hx).2
    have hyj : ZMod.castHom hd (ZMod m) y = j := (mem_filter.mp hy).2
    let b : Vertex hd i := ⟨a.val+x,by rw [map_add,a.property,hxi,zero_add]⟩
    let c : Vertex hd (i+j) := ⟨b.val+y,by rw [map_add,b.property,hyj]⟩
    refine ⟨(a,b,c),mem_indices.mpr ?_,?_⟩
    · simpa only [c,b,add_sub_cancel_left] using hxy
    · simp only [c,b,add_sub_cancel_left]

omit [NeZero m] in
lemma explicit (hd : m ∣ n) (i j : ZMod m) (hm : Matching M) :
    ExplicitDisjoint (indices hd i j M) := by
  constructor
  · intro a b c a' h h'
    have he := hm.2.1 (mem_indices.mp h) (mem_indices.mp h') rfl
    exact Subtype.ext (sub_right_inj.mp (Prod.mk.inj he).1)
  · intro a b c b' h h'
    have he := hm.2.2 (mem_indices.mp h) (mem_indices.mp h')
      (by simp only [sub_add_sub_cancel'])
    exact Subtype.ext (sub_left_inj.mp (Prod.mk.inj he).1)
  · intro a b c c' h h'
    have he := hm.1 (mem_indices.mp h) (mem_indices.mp h') rfl
    exact Subtype.ext (sub_left_inj.mp (Prod.mk.inj he).2)

lemma triangle_bound (hM : M ⊆ solutions (fiber A hd i) (fiber A hd j) (fiber A hd (i+j))) :
    #((graph (indices hd i j M)).cliqueFinset 3) ≤
      n/m * #(solutions (fiber A hd i) (fiber A hd j) (fiber A hd (i+j))) := by
  let S := solutions (fiber A hd i) (fiber A hd j) (fiber A hd (i+j))
  have he : #((indices hd i j S).map toTriangle) = n/m * #S := by
    rw [card_map,indices_card (A := A) (show S ⊆ _ from Subset.rfl)]
  apply le_trans _ he.le
  apply card_le_card
  intro t ht
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
  obtain ⟨a,b,c,habc,hab,hac,hbc⟩ := graph_triple hxy hxz hyz
  obtain ⟨c',hc'⟩ := Graph.in₀₁_iff.mp hab
  obtain ⟨b',hb'⟩ := Graph.in₀₂_iff.mp hac
  obtain ⟨a',ha'⟩ := Graph.in₁₂_iff.mp hbc
  refine mem_map.mpr ⟨(a,b,c),mem_indices.mpr (solution_iff.mpr ⟨⟨?_,?_⟩,?_⟩),habc⟩
  · exact (solution_iff.mp (hM (mem_indices.mp hc'))).1.1
  · exact (solution_iff.mp (hM (mem_indices.mp ha'))).1.2
  · simpa only [sub_add_sub_cancel'] using (solution_iff.mp (hM (mem_indices.mp hb'))).2

end CoprimeThirds.Rank.Local
