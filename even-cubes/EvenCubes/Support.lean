module

public import EvenCubes.Profile
public import EvenCubes.Threshold
public import EvenCubes.Kneser

/-! # Size of the occupied support

For a large sum-free set V, Kneser's inequality bounds the size of its union of
period cosets directly. This avoids needing a separate sharp bound for small
quotient orders.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace EvenCubes

open Kneser

/-- The complement of the units, including zero unless the ring is trivial. -/
noncomputable def nonunitRows (g : ℕ) [NeZero g] : Finset (ZMod g) := by
  classical
  exact univ.filter fun i => ¬ IsUnit i

variable {g : ℕ} [NeZero g] {A B C S X W V : Finset (ZMod g)} {f : ZMod g → ℝ}

@[simp] theorem mem_nonunitRows {i : ZMod g} : i ∈ nonunitRows g ↔ ¬ IsUnit i := by
  classical
  simp [nonunitRows]

omit [NeZero g] in
private theorem count_disjoint (hd : Disjoint A B) (ha : A ⊆ C) (hb : B ⊆ C) :
    #A + #B ≤ #C := by
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset ha hb)

private theorem count_disjoint_all (hd : Disjoint A B) : #A + #B ≤ g := by
  simpa [ZMod.card] using count_disjoint hd (subset_univ _) (subset_univ _)

/-- A unit generates all the additive translates, so it cannot preserve a
nonempty proper subset. -/
theorem period_subset_nonunitRows (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B) :
    period A ⊆ nonunitRows g := by
  intro u hu
  refine mem_nonunitRows.mpr fun h => ?_
  obtain ⟨v, hv⟩ := h.exists_left_inv
  have hmul (n : ℕ) : n • u ∈ period A := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul]; exact period_add ih hu
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have hab := hmul ((b - a) * v).val
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, hv, mul_one] at hab
  refine disjoint_left.mp hd ?_ hb
  simpa using mem_period.mp hab a ha

private theorem disjoint_period (hd : Disjoint (V + V) V) :
    Disjoint (V + V) (V + period (V + V)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨v, hv, u, hu, rfl⟩ := mem_add.mp hy
  apply disjoint_left.mp hd _ hv
  simpa using mem_period.mp (period_neg hu) _ hx

private theorem sum_free_period_bound (hv : V.Nonempty) (hd : Disjoint (V + V) V) :
    3 * #(V + period (V + V)) ≤ g + #(period (V + V)) ∧
    2 * #(V + period (V + V)) ≤ g := by
  have h₁ := count_disjoint_all (disjoint_period hd)
  have h₂ : #(period (V + V)) ≤ #(V + period (V + V)) := card_le_card_add_left hv
  have hk := kneser hv hv
  omega

private theorem avoid_period (hd : Disjoint (X + V) S) (hv : V ⊆ S)
    (hbig : #(V + period (V + V)) < 2 * #V) : Disjoint X (period (V + V)) := by
  refine disjoint_left.mpr fun x hx hp => ?_
  have hsub : {x} + V ⊆ X + V := add_subset_add_right (singleton_subset_iff.mpr hx)
  have h₁ : Disjoint ({x} + V) V := hd.mono hsub hv
  have h₂ : {x} + V ⊆ V + period (V + V) := by
    rw [add_comm]
    exact add_subset_add_left (singleton_subset_iff.mpr hp)
  have hc := count_disjoint h₁ h₂ (extend V (zero_period (V + V)))
  rw [card_singleton_add] at hc
  omega

/-- If the high level contains a unit, its sum with the unit part of the
low level contains zero. Its periods therefore lie outside the low level. -/
private theorem high_unit (hx : X.Nonempty) (hv : V.Nonempty)
    (hz : 0 ∈ X + V) (hw : W ⊆ S) (hs : S.Nonempty)
    (hd : Disjoint (X + V) S) (hpart : #V + #(W ∩ nonunitRows g) = #W) :
    #X + #W + #S ≤ g + #(nonunitRows g) := by
  have hp := period_subset_nonunitRows ⟨0, hz⟩ hs hd
  have hdis : Disjoint (period (X + V)) (W ∩ nonunitRows g) := by
    refine disjoint_left.mpr fun x hx hwx => disjoint_left.mp hd ?_ (hw (mem_inter.mp hwx).1)
    simpa using mem_period.mp hx _ hz
  have hc := count_disjoint hdis hp inter_subset_right
  have hk := kneser hx hv
  have h₁ := card_le_card (extend X (zero_period (X + V)))
  have h₂ := card_le_card (extend V (zero_period (X + V)))
  have h₃ := count_disjoint_all hd
  omega

/-- In the remaining case, the unit part of the low level is large. A
high-level row cannot translate it to a disjoint copy inside the same cosets. -/
private theorem high_nonunits (hx : X ⊆ nonunitRows g) (hv : V ⊆ S)
    (hfree : Disjoint (V + V) V) (hd : Disjoint (X + V) S)
    (hpart : #V + #(W ∩ nonunitRows g) = #W)
    (hδ : 6 * #(nonunitRows g) ≤ g) (hsize : 2 * g < 3 * (#X + #W)) : False := by
  have hc := card_le_card hx
  have hw := card_le_card (show W ∩ nonunitRows g ⊆ nonunitRows g from inter_subset_right)
  have hbig : g < 3 * #V := by omega
  have hv' : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨hk, ht⟩ := sum_free_period_bound hv' hfree
  have hp := period_subset_nonunitRows (add_nonempty.mpr ⟨hv', hv'⟩) hv' hfree
  have hdis := avoid_period hd hv (by omega)
  have h₁ := count_disjoint hdis hx hp
  have h₂ := card_le_card (extend V (zero_period (V + V)))
  omega

/-- Lemma 1, second assertion. The mean hypothesis here only needs κ = 0. -/
theorem Profile.support_bound (P : Profile S f) (hg : Odd g)
    (hmean : (g : ℝ) / 3 < ∑ i, f i) (hδ : 6 * #(nonunitRows g) ≤ g) :
    2 * #S ≤ g := by
  have hmean' : (Fintype.card (ZMod g) : ℝ) / 3 < ∑ i, f i := by rwa [ZMod.card]
  obtain ⟨t, ht, ht', hsize⟩ := exists_threshold f P.nonneg P.le_one hmean'
  rw [ZMod.card] at hsize
  let X := univ.filter fun i => 1 - t < f i
  let W := univ.filter fun i => t < f i
  let V := W \ nonunitRows g
  change 2 * g < 3 * (#X + #W) at hsize
  have hX {x} (hx : x ∈ X) : 1 - t < f x := (mem_filter.mp hx).2
  have hW {w} (hw : w ∈ W) : t < f w := (mem_filter.mp hw).2
  have hx : X ⊆ W := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by linarith [hX hi]⟩
  have hw : W ⊆ S := fun _ h => P.support _ (ht.trans (hW h))
  have hv : V ⊆ S := Subset.trans sdiff_subset hw
  have hu {v} (h : v ∈ V) : IsUnit v := by
    simpa using (mem_sdiff.mp h).2
  have hd : Disjoint (X + V) S := by
    refine disjoint_left.mpr fun x h hmem => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp h
    obtain ⟨v, hv'⟩ := (hu hb).exists_left_inv
    have hcop : IsCoprime a b := ⟨0, v, by simp [hv']⟩
    have hsum := P.triple _ (hw (hx ha)) _ (hv hb) hmem hcop
    linarith [hX ha, hW (mem_sdiff.mp hb).1, P.nonneg (a + b)]
  have hpart : #V + #(W ∩ nonunitRows g) = #W := card_sdiff_add_card_inter _ _
  by_cases hsub : X ⊆ nonunitRows g
  · have hm : (1 / 3 + (0 : ℝ)) * (g : ℝ) < ∑ i, f i := by linarith
    have hvD : V ⊆ shifts f 0 := fun _ h => P.mem_shifts le_rfl (hv h) (hu h)
    have hfree : Disjoint (V + V) V := by
      refine disjoint_left.mpr fun x h hx => ?_
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp h
      exact P.shifts_sum_free hg hm (hvD ha) (hvD hb) (hvD hx)
    exact (high_nonunits hsub hv hfree hd hpart hδ hsize).elim
  obtain ⟨x, hxx, hxu⟩ := not_subset.mp hsub
  have hunit : IsUnit x := by simpa using hxu
  have hneg : -x ∈ V := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [P.symm]
      exact hW (hx hxx)
    · simpa using hunit.neg
  have hz : 0 ∈ X + V := mem_add.mpr ⟨x, hxx, -x, hneg, add_neg_cancel _⟩
  have hc := high_unit ⟨x, hxx⟩ ⟨-x, hneg⟩ hz hw ⟨x, hw (hx hxx)⟩ hd hpart
  omega

end EvenCubes
