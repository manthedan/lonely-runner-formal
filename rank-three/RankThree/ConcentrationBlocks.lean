module

public import RankThree.Concentration
public import RankThree.BlocksExtend
public import RankThree.BlocksResidue

/-! The same scale works after excluding any b·p positions. -/

public section
namespace RankThree
open Finset

variable {ι : Type} {p q m A b : ℕ}

/-- A majority in a long sequence remains a majority on any sufficiently
large subfamily. We use the absolute bound on the number of exceptions. -/
theorem transfer_count (a : ι → ZMod q) {S T : Finset ι} {g : ZMod q}
    (hS : S.card < (S.filter (a · = g)).card + 2*m) (ht : T ⊆ S) :
    T.card < (T.filter (a · = g)).card + 2*m := by
  have h1 := card_filter_add_card_filter_not (s := S) (a · = g)
  have h2 := card_filter_add_card_filter_not (s := T) (a · = g)
  have h3 := card_le_card (filter_subset_filter (fun i => ¬a i = g) ht)
  omega

theorem transfer_value (a : ι → ZMod q)
    {S T : Finset ι} {g u : ZMod q}
    (hS : S.card < (S.filter (a · = g)).card + 2*m) (ht : T ⊆ S)
    (hu : 2*m ≤ (T.filter (a · = u)).card) : g = u := by
  by_contra hne
  have hh : T.filter (a · = u) ⊆ T.filter (fun i => ¬a i = g) := by
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, fun h => hne (h.symm.trans he)⟩
  have h1 := card_le_card hh
  have h2 := transfer_count a hS ht
  have h3 := card_filter_add_card_filter_not (s := T) (a · = g)
  omega

variable [DecidableEq ι] {a : ι → ZMod p × ZMod p × ZMod (p*q)} {S : Finset ι}

theorem scale_reserve (hp : 0 < p) (hq : 0 < q) (hbig : 8*(A+b) ≤ q)
    (hAD : ∀ U : Finset ι, A*p ≤ U.card →
      ∃ t ⊆ U, t.card = p ∧ ∑ i ∈ t, project (a i) = 0)
    (hfree : ∀ t ⊆ S, t.Nonempty → ∑ i ∈ t, a i ≠ 0)
    (hS : q*p ≤ S.card) :
    ∃ u : ZMod q, IsUnit u ∧ ∃ R, BlockPacking p (fun i => project (a i)) S R ∧
      R.card = 2*(A+b) ∧ ∀ t ∈ R, blockResidue a t = u := by
  obtain ⟨B, hB, hrem⟩ := pack_blocks hp _ hAD S
  have hlen := hB.near_full (q := q) (m := 0) (by simpa using hS) hrem
  obtain ⟨u, hu, hcount⟩ := concentration hq (m := A) (by omega) _ _
    (hB.residues_free hp hq hfree) (by omega)
  obtain ⟨R, hR, hc⟩ := exists_subset_card_eq
    (s := B.filter (blockResidue a · = u)) (n := 2*(A+b)) (by omega)
  exact ⟨u, hu, R, hB.restrict (hR.trans (filter_subset _ _)), hc,
    fun t ht => (mem_filter.mp (hR ht)).2⟩

/-- Reserve representatives of the scale, then pack afresh away from both
the reserve and the forbidden set. Extending twice transports the scale. -/
theorem pack_with_scale (hp : 0 < p) (hq : 0 < q) (hbig : 8*(A+b) ≤ q)
    (hAD : ∀ U : Finset ι, A*p ≤ U.card →
      ∃ t ⊆ U, t.card = p ∧ ∑ i ∈ t, project (a i) = 0)
    (hfree : ∀ t ⊆ S, t.Nonempty → ∑ i ∈ t, a i ≠ 0)
    (hS : q*p ≤ S.card)
    {u : ZMod q} {R : Finset (Finset ι)}
    (hR : BlockPacking p (fun i => project (a i)) S R)
    (hr : R.card = 2*(A+b)) (hu : ∀ t ∈ R, blockResidue a t = u)
    (I : Finset ι) (hI : I.card ≤ b*p) :
    ∃ C, BlockPacking p (fun i => project (a i)) (S \ I) C ∧
      ((S \ I) \ C.biUnion id).card < A*p ∧
      C.card < (C.filter (blockResidue a · = u)).card + 2*(A+b) ∧
      q ≤ (C.filter (blockResidue a · = u)).card + 3*(A+b) := by
  have hcost : (R.biUnion id ∪ I).card ≤ (2*(A+b)+b)*p := by
    refine (card_union_le _ _).trans ?_
    rw [Nat.add_mul, hR.covered_card, hr]
    exact Nat.add_le_add_left hI _
  obtain ⟨D, hD, hlen⟩ := pack_avoiding hp _ hAD hS hcost
  have hDR := hD.enlarge (sdiff_subset_sdiff_right S subset_union_left)
  have hDI := hD.enlarge (sdiff_subset_sdiff_right S subset_union_right)
  obtain ⟨B, hsub, hB, hb⟩ := (hR.join hDR).extend hp hAD
  have hb' := hB.near_full (q := q) (m := 0) (by simpa using hS) hb
  obtain ⟨g, _, hg⟩ := concentration hq (m := A) (by omega) _ _
    (hB.residues_free hp hq hfree) (by omega)
  have hgu : g = u := by
    apply transfer_value _ hg (subset_union_left.trans hsub)
    rw [filter_true_of_mem hu, hr]
    omega
  subst g
  have hd := transfer_count _ hg (subset_union_right.trans hsub)
  obtain ⟨C, hDC, hC, hc⟩ := hDI.extend hp hAD
  have hlen' := hC.near_full (q := q) (m := b)
    (hS.trans (card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hI _))) hc
  obtain ⟨g, _, hg⟩ := concentration hq (m := A+b) (by omega) _ _
    ((hC.enlarge sdiff_subset).residues_free hp hq hfree) (by omega)
  have hgu : g = u := transfer_value _ hg hDC (by omega)
  subst g
  exact ⟨C, hC, hc, hg, by omega⟩

end RankThree
