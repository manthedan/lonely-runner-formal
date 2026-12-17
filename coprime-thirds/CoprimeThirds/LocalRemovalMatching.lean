module

public import CoprimeThirds.DescentBase

/-! # A matching of solutions to one sum equation

Maximize a family on which the first coordinate, second coordinate
and sum are all injective. Deleting the three coordinate images
separately hits every solution.
-/

@[expose] public section
namespace CoprimeThirds.Rank.Local
open Finset
open scoped Pointwise

variable {n : ℕ} {X Y Z : Finset (ZMod n)}

def solutions (X Y Z : Finset (ZMod n)) :=
  (X ×ˢ Y).filter fun t => t.1 + t.2 ∈ Z

def Matching (M : Finset (ZMod n × ZMod n)) : Prop :=
  Set.InjOn Prod.fst (M : Set (ZMod n × ZMod n)) ∧ Set.InjOn Prod.snd (M : Set (ZMod n × ZMod n)) ∧
    Set.InjOn (fun t : ZMod n × ZMod n => t.1 + t.2) ↑M

lemma solution_iff {x y : ZMod n} :
    (x,y) ∈ solutions X Y Z ↔ (x ∈ X ∧ y ∈ Y) ∧ x+y ∈ Z := by
  simp [solutions]

private lemma extend {M : Finset (ZMod n × ZMod n)} {u : ZMod n × ZMod n}
    (hu : u ∉ M) (f : ZMod n × ZMod n → ZMod n)
    (hm : Set.InjOn f ↑M) (hf : f u ∉ M.image f) :
    Set.InjOn f ↑(insert u M) := by
  rw [coe_insert,Set.injOn_insert (show u ∉ (↑M : Set _) from hu)]
  exact ⟨hm,fun ⟨x,hx,he⟩ => hf (mem_image.mpr ⟨x,hx,he⟩)⟩

lemma matching_cover (X Y Z : Finset (ZMod n)) :
    ∃ M ⊆ solutions X Y Z, Matching M ∧
      Disjoint ((X \ M.image Prod.fst) + (Y \ M.image Prod.snd))
        (Z \ M.image (fun t => t.1 + t.2)) := by
  classical
  let S := (solutions X Y Z).powerset.filter Matching
  have hs : S.Nonempty := ⟨∅,by simp [S,Matching]⟩
  obtain ⟨M,hm,hmax⟩ := S.exists_max_image card hs
  obtain ⟨hm,hmatch⟩ := mem_filter.mp hm
  have hsub := mem_powerset.mp hm
  refine ⟨M,hsub,hmatch,disjoint_left.mpr ?_⟩
  intro z hz hz'
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz'
  have hne : (x,y) ∉ M := fun h => hx' (mem_image_of_mem Prod.fst h)
  have hnew : insert (x,y) M ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr
      ⟨solution_iff.mpr ⟨⟨hx,hy⟩,hz⟩,hsub⟩),?_⟩
    exact ⟨extend hne _ hmatch.1 hx',extend hne _ hmatch.2.1 hy',
      extend hne _ hmatch.2.2 hz'⟩
  have he := hmax _ hnew
  rw [card_insert_of_notMem hne] at he
  omega

lemma delete_bound {M : Finset (ZMod n × ZMod n)} (X : Finset (ZMod n))
    (f : ZMod n × ZMod n → ZMod n) {r : ℝ} (hm : (#M:ℝ) ≤ r) :
    (#X:ℝ) ≤ #(X \ M.image f) + r := by
  have h : #(X ∩ M.image f) ≤ #M := (card_le_card inter_subset_right).trans card_image_le
  apply le_trans _ (add_le_add_right hm _)
  have := card_sdiff_add_card_inter X (M.image f)
  exact_mod_cast (show #X ≤ #(X \ M.image f) + #M by omega)

end CoprimeThirds.Rank.Local
