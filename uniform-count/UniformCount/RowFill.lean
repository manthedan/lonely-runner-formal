module

public import UniformCount.RowExchange
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Filling after reserving a pool. Positive columns supply blocks of
cost w and value at least w. A negative column instead cancels a small
positive initial value, up to a bounded pivot adjustment. -/

public section
namespace UniformCount.Row
open Finset
variable {I V : Type} [DecidableEq I] [AddCommGroup V] {n w B : ℕ} {S U : Finset I}
  {y : I → ℤ} {v : I → V} {b : V}

theorem few (hy : ∀ i ∈ S, (y i).natAbs ≤ B) (h : ∀ i ∈ S, (fibre y S (y i)).card ≤ n) :
    S.card ≤ (2*B+1)*n := by
  have hc : (S.image y).card ≤ 2*B+1 := by
    apply (card_le_card (t := Icc (-(B:ℤ)) B) ?_).trans
    · rw [Int.card_Icc]; omega
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := hy i hi
    rw [mem_Icc]; omega
  have hs : S ⊆ (S.image y).biUnion (fibre y S) := fun i hi =>
    mem_biUnion.mpr ⟨_,mem_image_of_mem y hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  refine (card_le_card hs).trans ((card_biUnion_le_card_mul _ _ n ?_).trans
    (Nat.mul_le_mul_right _ hc))
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact h i hi

theorem fibre_loss (y : I → ℤ) (z : ℤ) (hs : U ⊆ S) :
    (fibre y S z).card ≤ (fibre y U z).card + (S.card - U.card) := by
  have sub : fibre y S z ⊆ fibre y U z ∪ (S \ U) := by unfold fibre; grind
  exact (card_le_card sub).trans ((card_union_le ..).trans (by rw [card_sdiff_of_subset hs]))

theorem fibre_sdiff (y : I → ℤ) (z : ℤ) (S T : Finset I) :
    (fibre y S z).card ≤ (fibre y (S \ T) z).card + T.card := by
  have sub : fibre y S z ⊆ fibre y (S \ T) z ∪ T := by unfold fibre; grind
  exact (card_le_card sub).trans (card_union_le ..)

omit [DecidableEq I] in
private theorem block (hc : Coherent y w v S b) (hw : 0 < w)
    {T : Finset I} (ht : T ⊆ S) (h : T.card = w) {z : ℤ} (hz : ∀ i ∈ T, y i = z) :
    ∑ i ∈ T, v i = z • b := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  rw [sum_congr rfl (fun j hj => hc.2.1 j (ht hj) i (ht hi)
    ((hz _ hj).trans (hz _ hi).symm)),sum_const,h,hc.2.2 i (ht hi),hz _ hi]

private theorem climb (hc : Coherent y w v S b) (hw : 0 < w) (d : ℕ)
    (hu : U ⊆ S) (hy : ∀ i ∈ U, (w:ℤ) ≤ y i ∧ y i ≤ B)
    (hs : d + (2*B+1)*w ≤ U.card) :
    ∃ T ⊆ U, ∃ r ≤ B, T.card + r ≤ d ∧ (∑ i ∈ T, v i) + r • b = d • b := by
  induction d using Nat.strong_induction_on generalizing U with
  | ind d ih =>
    by_cases hd : d ≤ B
    · exact ⟨∅,empty_subset _,d,hd,by simp,by simp⟩
    have big : ∃ i ∈ U, w ≤ (fibre y U (y i)).card := by
      by_contra! bad
      have := few (B := B) (S := U) (y := y) (fun i hi => by have := hy i hi; omega)
        (fun i hi => (bad i hi).le)
      omega
    obtain ⟨i,hi,hbig⟩ := big
    obtain ⟨T,hT,hcT⟩ := exists_subset_card_eq hbig
    have ht : T ⊆ U := hT.trans (filter_subset ..)
    have he := block hc hw (ht.trans hu) hcT (fun j hj => (mem_filter.mp (hT hj)).2)
    have := hy i hi
    obtain ⟨R,hR,r,hr,hsize,hval⟩ := ih (d-(y i).toNat) (by omega)
      (sdiff_subset.trans hu : U \ T ⊆ S) (fun j hj => hy j (mem_sdiff.mp hj).1)
      (by rw [card_sdiff_of_subset ht]; omega)
    have hdis := disjoint_sdiff.mono_right hR
    refine ⟨T ∪ R,union_subset ht (hR.trans sdiff_subset),r,hr,?_,?_⟩
    · rw [card_union_of_disjoint hdis]; omega
    rw [sum_union hdis,add_assoc,hval,he,← natCast_zsmul,← add_smul,← natCast_zsmul b d]
    congr 1; omega

private theorem descend (hc : Coherent y w v S b) (hw : 0 < w)
    (_hw' : w ≤ B) {z : ℤ} (hz : z < 0) (hz' : z.natAbs ≤ B)
    (d : ℕ) (hu : U ⊆ S) (hy : ∀ i ∈ U, y i = z) (hs : d*w ≤ U.card) :
    ∃ T ⊆ U, ∃ r ≤ B, T.card ≤ d*w ∧ (∑ i ∈ T, v i) + r • b + d • b = 0 := by
  induction d using Nat.strong_induction_on generalizing U with
  | ind d ih =>
    by_cases hd : d = 0
    · subst d; exact ⟨∅,empty_subset _,0,by omega,by simp,by simp⟩
    obtain ⟨T,ht,hT⟩ := exists_subset_card_eq ((Nat.le_mul_of_pos_left w
      (show 0 < d by omega)).trans hs)
    have he := block hc hw (ht.trans hu) hT (fun i hi => hy i (ht hi))
    by_cases hle : d ≤ z.natAbs
    · refine ⟨T,ht,z.natAbs-d,by omega,hT.le.trans (Nat.le_mul_of_pos_left _ (by omega)),?_⟩
      rw [he,← natCast_zsmul,← natCast_zsmul b d,← add_smul,← add_smul,
        show z + ↑(z.natAbs-d) + (d:ℤ) = 0 by omega,zero_smul]
    have hdiff : (d-z.natAbs)*w + w ≤ d*w := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨R,hR,r,hr,hsize,hval⟩ := ih (d-z.natAbs) (by omega)
      (sdiff_subset.trans hu : U \ T ⊆ S) (fun j hj => hy j (mem_sdiff.mp hj).1)
      (by rw [card_sdiff_of_subset ht]; omega)
    have hdis := disjoint_sdiff.mono_right hR
    refine ⟨T ∪ R,union_subset ht (hR.trans sdiff_subset),r,hr,?_,?_⟩
    · rw [card_union_of_disjoint hdis]; omega
    rw [sum_union hdis,he]
    have hzv : z • b + d • b = (d-z.natAbs) • b := by
      rw [← natCast_zsmul,← natCast_zsmul b (d-z.natAbs),← add_smul]; congr 1; omega
    rw [← hzv] at hval
    exact Eq.trans (by abel) hval

/-- Complete any small nonnegative number of selected pivots in the
quotient. The extra pivot makes the filler nonempty. -/
theorem fill (hc : Coherent y w v S b) (hw : 0 < w) (hw' : w ≤ B)
    (hu : U ⊆ S) (hy : ∀ i ∈ U, (y i).natAbs ≤ B)
    (hmin : ∀ i ∈ U, 0 < y i → (w:ℤ) ≤ y i)
    (hn : n • b = 0) (d : ℕ) (hd : d+1 ≤ n)
    (hp : B+1 ≤ (fibre y U w).card)
    (hneg : ∀ i ∈ U, y i < 0 → (d+1)*w ≤ (fibre y U (y i)).card)
    (hsize : n + (2*B+1)*w + (B+1) ≤ (U.filter fun i => y i ≠ 0).card) :
    ∃ F ⊆ U, F.Nonempty ∧ F.card ≤ n+(d+1)*w+B+1 ∧ (∑ i ∈ F, v i) + d • b = 0 := by
  obtain ⟨P,hP,hPc⟩ := exists_subset_card_eq hp
  have hpu := hP.trans (filter_subset ..)
  have step : ∃ T ⊆ U, Disjoint T P ∧ T.card ≤ n+(d+1)*w ∧
      ∃ r ≤ B, (∑ i ∈ T, v i) + r • b + (d+1) • b = 0 := by
    by_cases h : ∃ i ∈ U, y i < 0
    · obtain ⟨i,hi,hi'⟩ := h
      have hs := (filter_subset (fun j => y j = y i) U)
      obtain ⟨T,ht,r,hr,hc',hv⟩ := descend hc hw hw' hi' (hy i hi) _ (hs.trans hu)
        (fun _ hj => (mem_filter.mp hj).2) (hneg i hi hi')
      refine ⟨T,ht.trans hs,disjoint_left.mpr ?_,by omega,r,hr,hv⟩
      intro j hj hj'
      have := (mem_filter.mp (ht hj)).2
      have := (mem_filter.mp (hP hj')).2
      omega
    push Not at h
    let R := U.filter fun i => y i ≠ 0
    have hru : R \ P ⊆ U := sdiff_subset.trans (filter_subset ..)
    obtain ⟨T,ht,r,hr,hc',hv⟩ := climb (B := B) (U := R \ P) hc hw (n-(d+1)) (hru.trans hu)
      (fun i hi => by
        have := (mem_filter.mp (mem_sdiff.mp hi).1).2
        have h' := h i (hru hi)
        have := hy i (hru hi)
        exact ⟨hmin i (hru hi) (by omega), by omega⟩)
      (by have := card_le_card_sdiff_add_card (s := R) (t := P); unfold R at *; omega)
    refine ⟨T,ht.trans hru,disjoint_sdiff.symm.mono_left ht,by omega,r,hr,?_⟩
    rw [hv,← add_smul,Nat.sub_add_cancel hd,hn]
  obtain ⟨T,ht,hdis,ht',r,hr,hv⟩ := step
  obtain ⟨Q,hQ,hQc⟩ := exists_subset_card_eq ((Nat.succ_le_succ hr).trans_eq hPc.symm)
  have he : ∑ i ∈ Q, v i = (r+1) • b := by
    rw [sum_congr rfl (fun i hi => hc.1 i (hu (hpu (hQ hi))) (mem_filter.mp (hP (hQ hi))).2),
      sum_const,hQc]
  refine ⟨T ∪ Q,union_subset ht (hQ.trans hpu), (card_pos.mp (by omega : 0 < Q.card)).mono
    subset_union_right,(card_union_le ..).trans (by omega),?_⟩
  rw [sum_union (hdis.mono_right hQ),he,succ_nsmul]
  rw [succ_nsmul] at hv
  exact Eq.trans (by abel) hv

end UniformCount.Row
