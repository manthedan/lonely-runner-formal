module

public import CoprimeThirds.UniformRefine

/-! # A weighted regularity argument with prime-adapted parts

The graph is approximated by a real matrix constant on pairs of parts.
On each irregular rectangle one may change the approximation on one
subrectangle to gain a fixed fraction of the area in squared error. The
extra refinements needed to control prime constraints preserve this gain.
-/

@[expose] public section
namespace CoprimeThirds.Removal
open Finset Finpartition SimpleGraph

variable {α : Type} [DecidableEq α] [Fintype α]

def Blocks (P : Finpartition (univ : Finset α)) (f : α → α → ℝ) : Prop :=
  ∀ x y u v, P.part x = P.part u → P.part y = P.part v → f x y = f u v

lemma split_sum (P : Finpartition (univ : Finset α)) (f : α → ℝ) :
    ∑ x, f x = ∑ S ∈ P.parts, ∑ x ∈ S, f x := by
  conv_lhs => rw [← P.biUnion_parts, sum_biUnion P.disjoint]
  rfl

lemma split_sum₂ (P : Finpartition (univ : Finset α)) (f : α → α → ℝ) :
    ∑ x, ∑ y, f x y = ∑ S ∈ P.parts, ∑ T ∈ P.parts, ∑ x ∈ S, ∑ y ∈ T, f x y := by
  rw [split_sum P]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm (s:=P.parts)]
  exact sum_congr rfl fun x _ => split_sum P (f x)

variable (G : SimpleGraph α) [DecidableRel G.Adj]
noncomputable def edge (x y : α) : ℝ := if G.Adj x y then 1 else 0
noncomputable def loss (f : α → α → ℝ) (x y : α) := (edge G x y - f x y)^2

omit [Fintype α] [DecidableEq α] in
lemma sum_edge (A B : Finset α) :
    ∑ x ∈ A, ∑ y ∈ B, edge G x y = (#(G.interedges A B) : ℝ) := by
  rw [← sum_product' A B (edge G)]
  unfold edge
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

omit [Fintype α] [DecidableEq α] in
lemma density_mul (A B : Finset α) (ha : 0 < (#A:ℝ)) (hb : 0 < (#B:ℝ)) :
    ∑ x ∈ A, ∑ y ∈ B, edge G x y = (G.edgeDensity A B : ℝ) * #A * #B := by
  rw [sum_edge, edgeDensity_def]
  push_cast
  field_simp

omit [Fintype α] in
private lemma gain_sum {A B S T : Finset α} (hA : A ⊆ S) (hB : B ⊆ T)
    {f g : α → α → ℝ} {c : ℝ} (hf : ∀ x ∈ S, ∀ y ∈ T, f x y = c)
    (hg : ∀ x ∈ S, ∀ y ∈ T, g x y =
      if x ∈ A ∧ y ∈ B then (G.edgeDensity A B : ℝ) else f x y)
    (ha : 0 < (#A:ℝ)) (hb : 0 < (#B:ℝ)) :
    ∑ x ∈ S, ∑ y ∈ T, (loss G f x y - loss G g x y) =
      ((G.edgeDensity A B : ℝ) - c)^2 * #A * #B := by
  let d : ℝ := G.edgeDensity A B
  calc
    _ = ∑ x ∈ A, ∑ y ∈ B, (edge G x y * (2*(d-c)) + (c^2-d^2)) := by
      rw [← sum_subset hA]
      · refine sum_congr rfl fun x hx => ?_
        rw [← sum_subset hB]
        · refine sum_congr rfl fun y hy => ?_
          rw [loss,loss,hg x (hA hx) y (hB hy),ite_eq_left ⟨hx,hy⟩,hf x (hA hx) y (hB hy)]
          unfold d
          ring
        · intro y hy hn
          simp [loss,hg x (hA hx) y hy,hn]
      · intro x hx hn
        exact sum_eq_zero fun y hy => by simp [loss,hg x hx y hy,hn]
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, density_mul G _ _ ha hb]
      unfold d
      ring

omit [Fintype α] [DecidableEq α] in
private lemma witness (S T : Finset α) (c a : ℝ) (_ha : 0 < a) (ha1 : a ≤ 1)
    (hir : ¬ G.IsUniform a S T) :
    ∃ A ⊆ S, ∃ B ⊆ T, (#S:ℝ)*a ≤ #A ∧ (#T:ℝ)*a ≤ #B ∧
      a/2 ≤ |(G.edgeDensity A B : ℝ) - c| := by
  by_cases h : a/2 ≤ |(G.edgeDensity S T : ℝ) - c|
  · exact ⟨S,Subset.rfl,T,Subset.rfl,mul_le_of_le_one_right (by positivity) ha1,
      mul_le_of_le_one_right (by positivity) ha1,h⟩
  unfold SimpleGraph.IsUniform at hir
  push Not at hir
  obtain ⟨A,hA,B,hB,h1,h2,h3⟩ := hir
  refine ⟨A,hA,B,hB,h1,h2,?_⟩
  linarith [abs_sub_le (G.edgeDensity A B : ℝ) c (G.edgeDensity S T), abs_sub_comm c
    (G.edgeDensity S T : ℝ)]

noncomputable def irreg (a : ℝ) (S T : Finset α) : ℝ :=
  if G.IsUniform a S T then 0 else (#S:ℝ)*#T

private lemma correction (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (P : Finpartition (univ : Finset α)) (f : α → α → ℝ) (hf : Blocks P f) :
    ∃ A B : Finset α → Finset α → Finset α,
    ∀ (g : α → α → ℝ), ∀ S ∈ P.parts, ∀ T ∈ P.parts,
      (∀ x ∈ S, ∀ y ∈ T, g x y = if x ∈ A S T ∧ y ∈ B S T then
        (G.edgeDensity (A S T) (B S T) : ℝ) else f x y) →
      a^4 / 4 * irreg G a S T ≤ ∑ x ∈ S, ∑ y ∈ T, (loss G f x y - loss G g x y) := by
  classical
  let c (S T : Finset α) := if h : S.Nonempty ∧ T.Nonempty then
    f h.1.choose h.2.choose else 0
  have wh (S T : Finset α) : ∃ A B : Finset α,
      (G.IsUniform a S T → A = ∅) ∧ (¬G.IsUniform a S T →
        A ⊆ S ∧ B ⊆ T ∧ (#S:ℝ)*a ≤ #A ∧ (#T:ℝ)*a ≤ #B ∧
          a/2 ≤ |(G.edgeDensity A B : ℝ) - c S T|) := by
    by_cases h : G.IsUniform a S T
    · exact ⟨∅,∅,fun _ => rfl,fun h' => (h' h).elim⟩
    obtain ⟨A,hA,B,hB,h1,h2,h3⟩ := witness G S T (c S T) a ha ha1 h
    exact ⟨A,B,fun h' => (h h').elim,fun _ => ⟨hA,hB,h1,h2,h3⟩⟩
  choose A B hw using wh
  refine ⟨A,B,?_⟩
  intro g S hS T hT hg
  unfold irreg
  split_ifs with h
  · rw [mul_zero, show (∑ x ∈ S, ∑ y ∈ T, (loss G f x y - loss G g x y)) = 0 from
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => by
        simp [loss,hg _ hx _ hy,(hw S T).1 h]]
  obtain ⟨hA,hB,h1,h2,h3⟩ := (hw S T).2 h
  have hs := P.nonempty_of_mem_parts hS
  have ht := P.nonempty_of_mem_parts hT
  have hc : ∀ x ∈ S, ∀ y ∈ T, f x y = c S T := by
    intro x hx y hy
    rw [show c S T = f hs.choose ht.choose from dite_eq_left ⟨hs,ht⟩]
    apply hf
    · rw [P.part_eq_of_mem hS hx,P.part_eq_of_mem hS hs.choose_spec]
    · rw [P.part_eq_of_mem hT hy,P.part_eq_of_mem hT ht.choose_spec]
  rw [gain_sum G hA hB hc hg
    (lt_of_lt_of_le (mul_pos (by exact_mod_cast hs.card_pos) ha) h1)
    (lt_of_lt_of_le (mul_pos (by exact_mod_cast ht.card_pos) ha) h2)]
  calc
    _ = (a/2)^2 * ((#S:ℝ)*a) * ((#T:ℝ)*a) := by ring
    _ ≤ _ := by
      rw [← sq_abs ((G.edgeDensity (A S T) (B S T):ℝ) - _)]
      gcongr

noncomputable def error (f : α → α → ℝ) := ∑ x, ∑ y, loss G f x y

lemma improve (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (P : Finpartition (univ : Finset α)) (f : α → α → ℝ) (hf : Blocks P f) :
    ∃ (F : Finset (Finset α)) (g : α → α → ℝ),
      #F ≤ #P.parts + #P.parts * #P.parts + #P.parts * #P.parts ∧
      (∀ Q, Respects Q F → Blocks Q g) ∧
      a^4 / 4 * (∑ S ∈ P.parts, ∑ T ∈ P.parts, irreg G a S T) ≤ error G f - error G g := by
  obtain ⟨A,B,h⟩ := correction G a ha ha1 P f hf
  let D := P.parts ×ˢ P.parts
  let F := P.parts ∪ D.image (Function.uncurry A) ∪ D.image (Function.uncurry B)
  let g (x y : α) := if x ∈ A (P.part x) (P.part y) ∧ y ∈ B (P.part x) (P.part y)
    then (G.edgeDensity (A (P.part x) (P.part y)) (B (P.part x) (P.part y)) : ℝ)
    else f x y
  refine ⟨F,g,?_,?_,?_⟩
  · have ha' : #(D.image (Function.uncurry A)) ≤ #P.parts * #P.parts :=
      card_image_le.trans (card_product ..).le
    have hb' : #(D.image (Function.uncurry B)) ≤ #P.parts * #P.parts :=
      card_image_le.trans (card_product ..).le
    exact (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add_left ha' _)) hb')
  · intro Q hQ x y u v hx hy
    have part {r s : α} (he : Q.part r = Q.part s) : P.part r = P.part s := by
      have hs := P.part_mem.mpr (mem_univ s)
      apply P.part_eq_of_mem hs
      exact (hQ r s he _ (mem_union_left _ (mem_union_left _ hs))).mpr
        (P.mem_part_self.mpr (mem_univ s))
    have hd : (P.part u,P.part v) ∈ D :=
      mem_product.mpr ⟨P.part_mem.mpr (mem_univ _),P.part_mem.mpr (mem_univ _)⟩
    have hu : A (P.part u) (P.part v) ∈ F := mem_union_left _
      (mem_union_right _ (mem_image_of_mem (Function.uncurry A) hd))
    have hv : B (P.part u) (P.part v) ∈ F :=
      mem_union_right _ (mem_image_of_mem (Function.uncurry B) hd)
    unfold g
    simp only [part hx,part hy,hQ _ _ hx _ hu,hQ _ _ hy _ hv,hf x y u v (part hx) (part hy)]
  · unfold error
    simp only [← sum_sub_distrib]
    rw [split_sum₂ P]
    simp only [mul_sum]
    refine sum_le_sum fun S hS => sum_le_sum fun T hT => h g S hS T hT ?_
    intro x hx y hy
    simp only [g,P.part_eq_of_mem hS hx,P.part_eq_of_mem hT hy]

end CoprimeThirds.Removal
