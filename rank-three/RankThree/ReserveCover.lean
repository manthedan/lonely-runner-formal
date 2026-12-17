module

public import RankThree.ReserveDegree

/-! Small sets of positions representing every element of a subspace.
Each of n disjoint spanning families removes one degree of a polynomial
that vanishes on all subset sums. -/

@[expose] public section
namespace RankThree.Reserve
open Finset Module

variable {p : ℕ} [Fact p.Prime] {G ι : Type} [AddCommGroup G] [Module (ZMod p) G]
  [DecidableEq ι]

/-- The subspace is still spanned after fewer than k deletions. -/
def Supply (a : ι → G) (S : Finset ι) (W : Submodule (ZMod p) G) (k : ℕ) : Prop :=
  ∀ T : Finset ι, T.card < k → Submodule.span (ZMod p) (a '' ↑(S \ T)) = W

theorem Supply.remove {a : ι → G} {S : Finset ι} {W : Submodule (ZMod p) G}
    {k l : ℕ} (h : Supply a S W k) (B : Finset ι) (hb : B.card + l ≤ k) :
    Supply a (S \ B) W l := by
  intro T ht
  rw [sdiff_sdiff_left]
  exact h _ ((card_union_le B T).trans_lt (by omega))

omit [DecidableEq ι] in
private theorem propagate (a : ι → G) (B : Finset ι) (W : Submodule (ZMod p) G)
    (hb : Submodule.span (ZMod p) (a '' ↑B) = W)
    (f : G → ZMod p) (hf : ∀ i ∈ B, ∀ w ∈ W, f (w + a i) = f w) :
    ∀ v ∈ W, ∀ w ∈ W, f (w + v) = f w := by
  intro v hv
  have h : v ∈ Submodule.span (ZMod p) (a '' ↑B) := hb.symm ▸ hv
  clear hv
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hf i hi
  | zero => simp
  | add x y hx hy ihx ihy =>
    intro w hw
    rw [← add_assoc, ihy _ (W.add_mem hw (hb ▸ hx)), ihx _ hw]
  | smul c x hx ih =>
    have ht (n : ℕ) : ∀ w ∈ W, f (w + n • x) = f w := by
      induction n with
      | zero => simp
      | succ n jh =>
        intro w hw
        rw [succ_nsmul, ← add_assoc, ih _ (W.add_mem hw (W.nsmul_mem (hb ▸ hx) _)), jh _ hw]
    simpa only [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] using ht c.val

variable [Fintype G]

omit [DecidableEq ι] in
private theorem small_basis (hd : finrank (ZMod p) G ≤ 3) (a : ι → G) (S : Finset ι) :
    ∃ B ⊆ S, B.card ≤ 3 ∧
      Submodule.span (ZMod p) (a '' ↑B) = Submodule.span (ZMod p) (a '' ↑S) := by
  classical
  obtain ⟨b, h, he, -⟩ := Submodule.exists_fun_fin_finrank_span_eq (ZMod p) (a '' ↑S)
  choose i hi hai using h
  refine ⟨univ.image i, image_subset_iff.mpr (fun j _ => hi j), ?_, ?_⟩
  · apply card_image_le.trans
    rw [card_univ, Fintype.card_fin]
    exact (Submodule.finrank_le _).trans hd
  · rw [coe_image, Set.image_image, coe_univ, Set.image_univ, show (fun x => a (i x)) = b from funext hai]
    exact he

private theorem build (hd : finrank (ZMod p) G ≤ 3) (a : ι → G) (W : Submodule (ZMod p) G)
    (n : ℕ) (S : Finset ι) (hS : Supply a S W (3*n)) :
    ∃ R ⊆ S, R.card ≤ 3*n ∧ ∀ f : G → ZMod p, DiffDegree n f →
      (∀ T ⊆ R, f (∑ i ∈ T, a i) = 0) → ∀ w ∈ W, f w = 0 := by
  induction n generalizing S with
  | zero =>
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    intro f hf hz w _
    simpa using (hf 0 w).trans (show f 0 = 0 by simpa using hz ∅ (empty_subset _))
  | succ n ih =>
    obtain ⟨B, hB, hc, he⟩ := small_basis hd a S
    have hW : Submodule.span (ZMod p) (a '' ↑B) = W := by
      simpa only [sdiff_empty, ← he] using hS ∅ (by simp)
    obtain ⟨R, hR, hcR, h⟩ := ih _ (hS.remove B (by omega))
    refine ⟨B ∪ R, union_subset hB (hR.trans sdiff_subset),
      (card_union_le _ _).trans (by omega), ?_⟩
    intro f hf hz w hw
    have hbi (i) (hi : i ∈ B) (v) (hv : v ∈ W) : f (v + a i) = f v := by
      apply sub_eq_zero.mp
      refine h _ (hf (a i)) ?_ v hv
      intro T ht
      have hiT : i ∉ T := fun hi' => (mem_sdiff.mp (hR (ht hi'))).2 hi
      have ht' := ht.trans (subset_union_right (s₁ := B))
      have h' := hz (insert i T) (insert_subset (mem_union_left _ hi) ht')
      simpa only [sum_insert hiT, add_comm (a i), hz T ht', sub_zero] using h'
    simpa only [zero_add, show f 0 = 0 by simpa using hz ∅ (empty_subset _)] using
      propagate a B W hW f hbi w hw 0 W.zero_mem

/-- Uniform coverage in rank at most three. -/
theorem cover (hd : finrank (ZMod p) G ≤ 3) (a : ι → G) (W : Submodule (ZMod p) G)
    (S : Finset ι) (hS : Supply a S W (9*p)) :
    ∃ R ⊆ S, R.card ≤ 9*p ∧ ∀ w ∈ W, ∃ T ⊆ R, ∑ i ∈ T, a i = w := by
  let n := finrank (ZMod p) G * (p-1)
  have hn : 3*n ≤ 9*p := by
    unfold n
    have := Nat.mul_le_mul_right (p-1) hd
    omega
  obtain ⟨R, hR, hc, h⟩ := build hd a W n S (fun T ht => hS T (ht.trans_le hn))
  refine ⟨R, hR, hc.trans hn, ?_⟩
  intro w hw
  obtain ⟨f, hf, hfw, hz⟩ := point_indicator (p := p) w
  by_contra! hm
  exact one_ne_zero (hfw.symm.trans (h f hf (fun T ht => hz _ (hm T ht)) w hw))

end RankThree.Reserve
