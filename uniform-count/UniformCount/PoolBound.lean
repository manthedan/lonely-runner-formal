module

public import UniformCount.PoolSection
import Mathlib.Tactic.Abel

/-! From a fillable site and disjoint covering pools to (4).
An entire pool is treated as one switch. Its left side is fixed and
the right side may retain any of the unswitched first arms. -/

public section
namespace UniformCount.Switch
open Finset

variable {I J G V : Type} [DecidableEq I] [DecidableEq J]
  [AddCommGroup G] [AddCommGroup V] {m n q R : ℕ}

private theorem fresh_label (tag : I → J) (P : Switch I → Prop)
    (hc : ∀ e, P e → (e.used.image tag).card ≤ R)
    (T : Finset J) (ht : m*(3*R) < T.card)
    (E : Fin m → Switch I) (h : ∀ i, Config P (E i)) :
    ∃ j ∈ T, ∀ i, j ∉ (E i).used.image tag := by
  let f := fun i => (E i).used.image tag
  have hsize := card_biUnion_le_card_mul univ f (3*R) (fun i _ => config_cost tag P hc _ (h i))
  rw [card_univ, Fintype.card_fin] at hsize
  obtain ⟨j,hj,hn⟩ := exists_mem_notMem_of_card_lt_card (hsize.trans_lt ht)
  exact ⟨j,hj,fun i hi => hn (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)⟩

/-- A site requires only a sum in H before the correction. The labels T
denote disjoint pools. The map tag assigns one label per position. -/
theorem pool_bound [Finite G] [Finite V] (hm : 1 ≤ m) (hn : ∀ v : V, n • v = 0)
    (a : I → G) {ι : ZMod q →+ G} (π : G →+ V) (he : π.ker = ι.range)
    (A : Finset (ZMod q)) (hA : A.card < m)
    (ha : ∀ t : Finset I, t.Nonempty → ∀ c, ∑ i ∈ t, a i = ι c → c ∈ A)
    (H : AddSubgroup V) (tag : I → J) (P : Switch I → Prop)
    (hc : ∀ e, P e → (e.used.image tag).card ≤ R)
    (hv : ∀ e, P e → π (delta a e) ∈ H)
    (T : Finset J) (ht : m*(3*R) + R + 3 ≤ T.card) (B : J → Finset I)
    (cover : ∀ j ∈ T, ∀ v : H, ∃ e, P e ∧ (∀ i ∈ e.used, tag i = j) ∧
      π (delta a e) = v ∧ e.left = B j)
    (site : ∀ E : Fin m → Switch I, Pairwise (fun i j => Disjoint (E i).used (E j).used) →
      (∀ i, Config P (E i) ∧ π (delta a (E i)) = 0) →
      ∀ j ∈ T, (∀ i, j ∉ (E i).used.image tag) →
      ∃ F : Finset I, F.Nonempty ∧ (∀ i, Disjoint F (E i).used) ∧ j ∉ F.image tag ∧
        π (((∑ i ∈ F, a i) + ∑ k, ∑ i ∈ (E k).left, a i) + ∑ i ∈ B j, a i) ∈ H) :
    ∃ D : Finset I, (D.image tag).card ≤ m*(3*R) ∧
      ∀ K : AddSubgroup G, K ≤ AddSubgroup.closure
        {x | ∃ e, P e ∧ Disjoint D e.used ∧ delta a e = x} →
        Nat.card K ≤ (m-1).factorial * Nat.card H ∧
        ∀ x ∈ K, (π x = 0 → (m-1).factorial • x = 0) ∧ ((m-1).factorial*n) • x = 0 := by
  obtain ⟨D,hD,clean⟩ := remove_configs hm a π he A hA ha tag P hc (by
    intro E hd h
    obtain ⟨j,hj,hfresh⟩ := fresh_label tag P hc T (by omega) E (fun i => (h i).1)
    obtain ⟨F,hF,hdis,hout,hmem⟩ := site E hd h j hj hfresh
    obtain ⟨e,_,het,hv',hl⟩ := cover j hj (-⟨_,hmem⟩)
    have hr (x) (hx : x ∈ e.right) := het x (mem_union_right _ hx)
    have hfr : Disjoint F e.right :=
      disjoint_left.mpr fun i hi hi' => hout (mem_image.mpr ⟨i,hi,hr i hi'⟩)
    refine ⟨F ∪ e.right, hF.mono subset_union_left, ?_, ?_⟩
    · intro k
      exact disjoint_union_left.mpr ⟨hdis k, disjoint_left.mpr fun i hi hi' =>
        hfresh k (mem_image.mpr ⟨i,hi',hr i hi⟩)⟩
    · rw [sum_union hfr]
      let X := ((∑ i ∈ F, a i) + ∑ k, ∑ i ∈ (E k).left, a i) + ∑ i ∈ B j, a i
      have hzero : π (X + delta a e) = 0 := by rw [map_add, hv']; exact add_neg_cancel _
      refine Eq.trans (congrArg π ?_) hzero
      unfold X delta
      rw [hl]
      abel)
  have ht' : R + 3 ≤ (T \ D.image tag).card := by
    have := card_le_card_sdiff_add_card (s := T) (t := D.image tag)
    omega
  obtain ⟨L,hL⟩ := pool_section a π H tag P D hc hv clean _ ht' (by exact disjoint_sdiff.symm) (by
    intro j hj v
    obtain ⟨e, hp, he, hz, _⟩ := cover j (mem_sdiff.mp hj).1 v
    exact ⟨e,hp,he,hz⟩)
  refine ⟨D,hD,?_⟩
  intro K hK
  have hk (x) (hx : x ∈ K) (hz : π x = 0) : (m-1).factorial • x = 0 := by
    obtain ⟨v,hv,he⟩ := hL x (hK hx)
    rw [he, show v = 0 from Subtype.ext (hv.symm.trans hz), map_zero]
  have hsub : K.map π ≤ H := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,hv,_⟩ := hL x (hK hx)
    rw [hv]
    exact v.property
  refine ⟨(cyclic_kernel_bound π he K (Nat.factorial_pos _) hk).trans
    (Nat.mul_le_mul_left _ (AddSubgroup.card_le_of_le hsub)), ?_⟩
  intro x hx
  refine ⟨hk _ hx, ?_⟩
  rw [mul_smul]
  exact hk _ (K.nsmul_mem hx n) (by rw [map_nsmul, hn])

end UniformCount.Switch
