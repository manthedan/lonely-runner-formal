module

public import CoprimeThirds.RankBase

/-! # Sorting a sum equation with one exceptional pair

Cauchy–Davenport supplies a solution avoiding any prescribed pair.
When the output set is a singleton we put a summand on the other side
of the equation first.
-/

@[expose] public section
namespace CoprimeThirds.Rank
open Finset
open scoped Pointwise

variable {p : ℕ} [NeZero p] {Q : ℝ}

private lemma avoid_target (hp : p.Prime) {A B C : Finset (ZMod p)}
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : 1 < #C)
    (ht : p+3 ≤ #A + #B + #C) (z : ZMod p) :
    ∃ x ∈ A, ∃ y ∈ B, x+y ∈ C ∧ x+y ≠ z := by
  have h := ZMod.cauchy_davenport hp ha hb
  have hu : #((A+B) ∪ C) ≤ p := by
    simpa only [card_univ,ZMod.card] using card_le_card (subset_univ ((A+B) ∪ C))
  have := card_union_add_card_inter (A+B) C
  obtain ⟨s,hs,hne⟩ := exists_mem_ne (show 1 < #((A+B) ∩ C) by omega) z
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hs
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h₁
  exact ⟨x,hx,y,hy,h₂,hne⟩

lemma avoid_pair (hp : p.Prime) {A B C : Finset (ZMod p)}
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (ht : p+3 ≤ #A + #B + #C) (a b : ZMod p) :
    ∃ x ∈ A, ∃ y ∈ B, x+y ∈ C ∧ (x ≠ a ∨ y ≠ b) := by
  by_cases h : 1 < #C
  · obtain ⟨x,hx,y,hy,hxy,hne⟩ := avoid_target hp ha hb h ht (a+b)
    exact ⟨x,hx,y,hy,hxy,by by_contra! he; exact hne (congrArg₂ (· + ·) he.1 he.2)⟩
  have hle : #B ≤ p := by simpa only [card_univ,ZMod.card] using card_le_card (subset_univ B)
  have ha' : 1 < #A := by omega
  have hb' : (-B).Nonempty := card_pos.mp (by rw [card_neg]; exact card_pos.mpr hb)
  obtain ⟨s,hs,t,ht',hmem,hne⟩ := avoid_target hp hc hb' ha'
    (by rw [card_neg]; omega) a
  obtain ⟨y,hy,rfl⟩ := mem_neg.mp ht'
  exact ⟨_,hmem,y,hy,by simpa [add_assoc] using hs,Or.inl hne⟩

private lemma sorted_equiv (f : ZMod p → ℝ) :
    ∃ e : Fin p ≃ ZMod p, Antitone (f ∘ e) := by
  let g : Fin p ≃ ZMod p := Fintype.equivOfCardEq (by rw [ZMod.card,Fintype.card_fin])
  exact ⟨(Tuple.sortDesc (f ∘ g)).trans g,Tuple.antitone_sortDesc (f ∘ g)⟩

omit [NeZero p] in
private lemma initial {f : ZMod p → ℝ} {e : Fin p ≃ ZMod p} (hs : Antitone (f ∘ e))
    {i : Fin p} {x : ZMod p} (hx : x ∈ (Iic i).image e) : f (e i) ≤ f x := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact hs (mem_Iic.mp hj)

omit [NeZero p] in
private lemma unsort {f : ZMod p → ℝ} {e : Fin p ≃ ZMod p}
    (h : Flat (f ∘ e)) : Flat f := by
  intro i j
  simpa using h (e.symm i) (e.symm j)

/-- Averaging on an arbitrary prime coordinate follows from the
nonincreasing version, with a freely chosen exception (a,b). -/
theorem unordered (hp : p.Prime) (hQ : 2 ≤ Q) (hs : Sorted p Q)
    (A B C : ZMod p → ℝ) (hA : UnitRow A) (hB : UnitRow B) (hC : UnitRow C)
    (a b : ZMod p) (h : ∀ x y, x ≠ a ∨ y ≠ b →
      L Q (A x) + L Q (B y) + L Q (C (x+y)) ≤ 1) :
    Conclusion Q A B C := by
  obtain ⟨e,he⟩ := sorted_equiv A
  obtain ⟨f,hf⟩ := sorted_equiv B
  obtain ⟨g,hg⟩ := sorted_equiv C
  have had : Admissible (L Q ∘ (A ∘ e)) (L Q ∘ (B ∘ f)) (L Q ∘ (C ∘ g)) := by
    intro i j k hijk
    have card (u : Fin p ≃ ZMod p) (v : Fin p) : #((Iic v).image u) = v.val+1 := by
      rw [card_image_of_injective _ u.injective,Fin.card_Iic]
    obtain ⟨x,hx,y,hy,hxy,hne⟩ := avoid_pair hp
      (show ((Iic i).image e).Nonempty from ⟨_,mem_image_of_mem _ (mem_Iic.mpr le_rfl)⟩)
      (show ((Iic j).image f).Nonempty from ⟨_,mem_image_of_mem _ (mem_Iic.mpr le_rfl)⟩)
      (show ((Iic k).image g).Nonempty from ⟨_,mem_image_of_mem _ (mem_Iic.mpr le_rfl)⟩)
      (by rw [card,card,card]; omega) a b
    have hm := (strict hQ).monotone
    exact (add_le_add (add_le_add (hm (initial he hx)) (hm (initial hf hy)))
      (hm (initial hg hxy))).trans (h x y hne)
  have hr := hs (A ∘ e) (B ∘ f) (C ∘ g) (fun _ => hA _) (fun _ => hB _)
    (fun _ => hC _) he hf hg had
  have hm (u : Fin p ≃ ZMod p) (v : ZMod p → ℝ) : mean (v ∘ u) = mean v := by
    simp only [mean, Function.comp_apply, Equiv.sum_comp, Fintype.card_fin, ZMod.card]
  unfold Conclusion at hr ⊢
  simp only [hm,Fintype.card_fin,ZMod.card] at hr ⊢
  refine ⟨hr.1,fun hlt heq => ?_⟩
  obtain ⟨ha,hb,hc⟩ := hr.2 hlt heq
  exact ⟨unsort ha,unsort hb,unsort hc⟩

end CoprimeThirds.Rank
