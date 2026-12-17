module

public import EvenCubes.ImprimitiveGrouping

/-! # Cycle partitions in imprimitive groups

A nontrivial block and its translates give a map from points to blocks.
Group the cycles of a permutation by their images under this map. Each image
is an orbit of blocks. Every cycle in that cell meets each of its blocks
equally often, and together the cycles cover all those blocks.
-/

public section
open Equiv Equiv.Perm Finset MulAction
open scoped Pointwise
namespace EvenCubes.Imprimitive

variable {n b : ℕ} {σ : Perm (Fin n)} {H : Subgroup (Perm (Fin n))}

/-- Label every point by its unique block. The fibers have constant size
and translation by any subgroup element respects labels. -/
private theorem block_map (htrans : IsPretransitive H (Fin n))
    (himp : ¬ IsPreprimitive H (Fin n)) (hmem : σ ∈ H) :
    ∃ (b : ℕ) (f : Fin n → Set (Fin n)), 1 < b ∧ b < n ∧ b ∣ n ∧
      (∀ x, #{y | f y = f x} = b) ∧ ∀ (k : ℤ) x, f ((σ ^ k) x) = (σ ^ k) • f x := by
  classical
  have hex : ∃ B : Set (Fin n), IsBlock H B ∧ ¬ IsTrivialBlock B := by
    by_contra! h
    exact himp ⟨fun {B} => h B⟩
  obtain ⟨B,hB,hnt⟩ := hex
  obtain ⟨hsub,hne⟩ := not_or.mp hnt
  have hnt' := Set.not_subsingleton_iff.mp hsub
  have hp := (hB.isBlockSystem hnt'.nonempty).1.2
  choose f hf hu using hp
  refine ⟨B.ncard,f,Set.one_lt_ncard_iff_nontrivial.mpr hnt',?_,?_,?_,?_⟩
  · simpa [Set.ncard_univ] using Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hne)
  · simpa using hB.ncard_dvd_card hnt'.nonempty
  · intro x
    have he : (↑({y | f y = f x} : Finset (Fin n)) : Set (Fin n)) = f x := by
      ext y
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h ▸ (hf y).2, fun h => (hu y _ ⟨(hf x).1, h⟩).symm⟩
    rw [← Set.ncard_coe_finset,he]
    obtain ⟨g,hg⟩ := (hf x).1
    rw [← hg,Set.ncard_smul_set]
  · intro k x
    let g : H := ⟨σ ^ k, H.zpow_mem hmem k⟩
    change f (g • x) = g • f x
    apply Eq.symm
    apply hu
    refine ⟨?_, Set.smul_mem_smul_set_iff.mpr (hf x).2⟩
    obtain ⟨t,ht⟩ := (hf x).1
    exact ⟨g*t, (mul_smul g t B).trans (congrArg (g • ·) ht)⟩

section Cycles

variable {α : Type} [Fintype α] [DecidableEq α] (p : Perm α)

/-- The cycle factors count only the moving cycles. Add the fixed points as
a second summand so that the lengths give all parts of the partition. -/
private def cycles : Finset (Perm α ⊕ α) := p.cycleFactorsFinset.disjSum p.supportFinsetᶜ

private def pts : Perm α ⊕ α → Finset α := Sum.elim supportFinset (fun x => {x})

private theorem cycle_data {i : Perm α ⊕ α} (hi : i ∈ cycles p) :
    (pts i).Nonempty ∧ p.IsCycleOn (pts i) := by
  rcases mem_disjSum.mp hi with ⟨c,hc,rfl⟩ | ⟨x,hx,rfl⟩
  · exact ⟨(mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset,
      isCycleOn_supportFinset_of_mem_cycleFactorsFinset hc⟩
  · exact ⟨singleton_nonempty _, by
      simpa [pts] using isCycleOn_singleton.mpr (notMem_supportFinset_iff.mp (mem_compl.mp hx))⟩

private theorem cycles_cover (x : α) : ∃ i ∈ cycles p, x ∈ pts i := by
  by_cases hx : x ∈ p.supportFinset
  · obtain ⟨c,hc,hx⟩ := mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mp hx
    exact ⟨.inl c,inl_mem_disjSum.mpr hc,hx⟩
  · exact ⟨.inr x,inr_mem_disjSum.mpr (mem_compl.mpr hx),mem_singleton_self _⟩

private theorem cycles_disjoint : (cycles p : Set (Perm α ⊕ α)).PairwiseDisjoint pts := by
  intro i hi j hj h
  rcases mem_disjSum.mp hi with ⟨c,hc,rfl⟩ | ⟨x,hx,rfl⟩ <;>
    rcases mem_disjSum.mp hj with ⟨d,hd,rfl⟩ | ⟨y,hy,rfl⟩
  · exact (p.cycleFactorsFinset_pairwise_disjoint hc hd (mt (congrArg Sum.inl) h)).disjoint_supportFinset
  · exact disjoint_singleton_right.mpr
      (fun hcy => mem_compl.mp hy (mem_cycleFactorsFinset_supportFinset_le hc hcy))
  · exact disjoint_singleton_left.mpr
      (fun hdx => mem_compl.mp hx (mem_cycleFactorsFinset_supportFinset_le hd hdx))
  · exact disjoint_singleton.mpr (mt (congrArg Sum.inr) h)

private theorem lengths : (cycles p).val.map (fun i => (pts i).card) = p.partition.parts := by
  have he {ι : Type} (s : Finset ι) (f : ι → ℕ) :
      s.val.map f = ∑ i ∈ s, ({f i} : Multiset ℕ) := by
    rw [sum_eq_multiset_sum, ← Multiset.sum_map_singleton (s.val.map f), Multiset.map_map]
    rfl
  rw [he, cycles, sum_disjSum, parts_partition, cycleType_def, he]
  simp only [pts,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,card_singleton,
    sum_const,Multiset.nsmul_singleton,card_compl]

end Cycles

open scoped Classical

variable {f : Fin n → Set (Fin n)}

/-- Every block visited by a cycle belongs to the orbit of any one of
its labels. Conversely, every block in that orbit occurs on the cycle. -/
private theorem image_orbit
    (hf : ∀ (k : ℤ) x, f ((σ ^ k) x) = (σ ^ k) • f x)
    {s : Finset (Fin n)} (hs : σ.IsCycleOn s) {B : Set (Fin n)} (hB : B ∈ s.image f) :
    (↑(s.image f) : Set (Set (Fin n))) = Set.range (fun k : ℤ => (σ ^ k) • B) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
  rw [coe_image, ← hs.range_zpow hx, ← Set.range_comp]
  simp [Function.comp_def, hf]

/-- The number of blocks visited by a cycle divides the cycle length.
A power taking one point to another bijects the corresponding fibers. -/
private theorem image_dvd
    (hf : ∀ (k : ℤ) x, f ((σ ^ k) x) = (σ ^ k) • f x)
    {s : Finset (Fin n)} (hs : σ.IsCycleOn s) (hp : s.Nonempty) :
    (s.image f).card ∣ s.card := by
  obtain ⟨x,hx⟩ := hp
  refine ⟨#{y ∈ s | f y = f x}, ?_⟩
  conv_lhs => rw [card_eq_sum_card_image f]
  rw [← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro B hB
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hB
  obtain ⟨k,hk⟩ := hs.2 hy hx
  apply card_equiv (σ ^ k)
  intro z
  have hmem : (σ ^ k) z ∈ s ↔ z ∈ s := by
    constructor
    · intro hz
      have h : (σ ^ (-k)) ((σ ^ k) z) ∈ s := by
        change _ ∈ (↑s : Set (Fin n))
        rw [← hs.range_zpow hz]
        exact Set.mem_range_self _
      simpa using h
    · intro hz
      change _ ∈ (↑s : Set (Fin n))
      rw [← hs.range_zpow hz]
      exact Set.mem_range_self _
  rw [mem_filter,mem_filter,hmem,← hk,hf,hf]
  exact and_congr_right' (MulAction.injective (σ ^ k)).eq_iff.symm

/-- The union of the cycles with label-set `U` is precisely the preimage
of `U` under the map from points to blocks. -/
private theorem union_eq
    (hf : ∀ (k : ℤ) x, f ((σ ^ k) x) = (σ ^ k) • f x)
    {i : Perm (Fin n) ⊕ Fin n} (hi : i ∈ cycles σ) :
    ((cycles σ).filter fun j => (pts j).image f = (pts i).image f).biUnion pts =
      ({x | f x ∈ (pts i).image f} : Finset (Fin n)) := by
  ext x
  rw [mem_biUnion,mem_filter, and_iff_right (mem_univ x)]
  constructor
  · rintro ⟨j,hj,hx⟩
    rw [← (mem_filter.mp hj).2]
    exact mem_image_of_mem _ hx
  · intro hx
    obtain ⟨j,hj,hx'⟩ := cycles_cover σ x
    refine ⟨j,mem_filter.mpr ⟨hj,?_⟩,hx'⟩
    apply coe_injective
    exact (image_orbit hf (cycle_data σ hj).2 (mem_image_of_mem f hx')).trans
      (image_orbit hf (cycle_data σ hi).2 hx).symm

private theorem preimage_card
    (hb : ∀ x, #{y | f y = f x} = b) (s : Finset (Fin n)) :
    #{x | f x ∈ s.image f} = (s.image f).card * b := by
  have hmap : Set.MapsTo f ↑({x | f x ∈ s.image f} : Finset (Fin n)) ↑(s.image f) :=
    fun _ hx => (mem_filter.mp hx).2
  rw [card_eq_sum_card_fiberwise hmap, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro B hB
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
  rw [← hb x]
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and]
  exact and_iff_right_of_imp (fun he => he.symm ▸ mem_image_of_mem f hx)

/-- Combining all fibers of a map preserves the multiset of lengths. -/
private theorem join_fibers {ι κ : Type} [DecidableEq κ] (s : Finset ι)
    (g : ι → κ) (L : ι → ℕ) :
    ((s.image g).val.map (fun U => (s.filter (fun i => g i = U)).val.map L)).join =
      s.val.map L := by
  have he (t : Finset ι) : t.val.map L = ∑ i ∈ t, ({L i} : Multiset ℕ) := by
    rw [sum_eq_multiset_sum, ← Multiset.sum_map_singleton (t.val.map L), Multiset.map_map]
    rfl
  rw [Multiset.join, ← sum_eq_multiset_sum]
  simp_rw [he]
  exact sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem g hi) _

/-- For each block orbit, the cycles above it give a cell with the required
divisibility and total length. -/
private theorem fiber_cell
    (hb : ∀ x, #{y | f y = f x} = b)
    (hf : ∀ (k : ℤ) x, f ((σ ^ k) x) = (σ ^ k) • f x)
    {i : Perm (Fin n) ⊕ Fin n} (hi : i ∈ cycles σ) :
    Cell b (((cycles σ).filter (fun j => (pts j).image f = (pts i).image f)).val.map
      fun j => (pts j).card) := by
  refine ⟨((pts i).image f).card, card_pos.mpr ((cycle_data σ hi).1.image _),?_,?_⟩
  · have hd : (↑((cycles σ).filter fun j => (pts j).image f = (pts i).image f) :
        Set (Perm (Fin n) ⊕ Fin n)).PairwiseDisjoint pts := by
      intro j hj k hk h
      exact cycles_disjoint σ (mem_filter.mp hj).1 (mem_filter.mp hk).1 h
    rw [← sum_eq_multiset_sum, ← card_biUnion hd, union_eq hf hi, preimage_card hb]
  · intro l hl
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hl
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    obtain ⟨hp,hs⟩ := cycle_data σ hj
    exact ⟨card_pos.mpr hp, he ▸ image_dvd hf hs hp⟩

end EvenCubes.Imprimitive

namespace EvenCubes
open Imprimitive

/-- The block-orbit decomposition of Eberhard–Mellon, Lemma 3.1, in arbitrary
degree and for any number of cycles, including fixed points. -/
theorem imprimitive_partition {n : ℕ} {σ : Perm (Fin n)} {H : Subgroup (Perm (Fin n))}
    (htrans : IsPretransitive H (Fin n)) (himp : ¬ IsPreprimitive H (Fin n)) (hmem : σ ∈ H) :
    ∃ b : ℕ, 1 < b ∧ b < n ∧ b ∣ n ∧ ∃ D : Multiset (Multiset ℕ),
      D.join = σ.partition.parts ∧ ∀ s ∈ D, Cell b s := by
  classical
  obtain ⟨b,f,hb,hlt,hd,hcard,hf⟩ := block_map htrans himp hmem
  let g := fun i : Perm (Fin n) ⊕ Fin n => (pts i).image f
  let L := fun i : Perm (Fin n) ⊕ Fin n => (pts i).card
  refine ⟨b,hb,hlt,hd,_,(join_fibers (cycles σ) g L).trans (lengths σ),?_⟩
  intro s hs
  obtain ⟨U,hU,rfl⟩ := Multiset.mem_map.mp hs
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
  exact fiber_cell hcard hf hi

/-- Specialize the decomposition to coprime four-part compositions. -/
theorem imprimitive_cells {n x y z : ℕ} {σ : Perm (Fin n)} {H : Subgroup (Perm (Fin n))}
    (htrans : IsPretransitive H (Fin n)) (himp : ¬ IsPreprimitive H (Fin n)) (hmem : σ ∈ H)
    (ht : σ.partition.parts = {x,y,z,n-x-y-z})
    (hcop : Nat.Coprime (Nat.gcd (Nat.gcd x y) z) n) : HasCellPartition n (x,y,z) := by
  obtain ⟨b,hb,hlt,hd,D,hD,hc⟩ := imprimitive_partition htrans himp hmem
  refine grouped hb hlt hd hcop ?_ (hD.trans ht) hc
  have he := σ.partition.parts_sum
  rw [ht,Fintype.card_fin] at he
  simpa [add_assoc] using he

end EvenCubes
