module

public import CoprimeThirds.BlockCriterion
public import CoprimeThirds.BlockModel
public import CoprimeThirds.BlockGroup
public import CoprimeThirds.BlockCell

/-! # Eberhard–Mellon Lemma 3.1

The common-divisor case uses one cell per cycle. For relatively
prime lengths the exact size of the blocks can be read from the
grouping, and every valid grouping gives a full stabilizer.
-/

@[expose] public section
namespace CoprimeThirds.Imprimitive
open Equiv Multiset

variable {n b : ℕ}

theorem realize_cells (σ : Perm (Fin n)) {D : Multiset (Multiset ℕ)}
    (hb : 1 < b) (hlt : b < n) (hd : D.join = σ.partition.parts)
    (hc : ∀ s ∈ D, Cell b s) : InBlocks σ b := by
  obtain ⟨β,_,_,g,f,h,hf⟩ := block_model cell_model σ hb hd hc
  obtain ⟨H,hH⟩ := block_group σ f g h hb hlt hf
  exact ⟨hb,hlt,β,inferInstance,inferInstance,f,H,hf,hH⟩

theorem common_blocks {p : ℕ} (σ : Perm (Fin n))
    (hk : 1 < σ.partition.parts.card) (hp : p.Prime)
    (hd : p ∣ σ.partition.parts.gcd) : InBlocks σ p := by
  have hh (x : ℕ) (hx : x ∈ σ.partition.parts) : 0 < x ∧ p ∣ x :=
    ⟨σ.partition.parts_pos hx,Multiset.dvd_gcd.mp hd _ hx⟩
  have hlt : p < n := by
    have hn := sum_bound hh
    rw [σ.partition.parts_sum.trans (Fintype.card_fin n)] at hn
    exact (lt_mul_of_one_lt_left hp.pos hk).trans_le hn
  apply realize_cells (D := σ.partition.parts.map fun x => {x}) σ hp.one_lt hlt
  · exact Multiset.sum_map_singleton _
  intro s hs
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hs
  obtain ⟨hx',hpx⟩ := hh x hx
  refine ⟨x/p,Nat.div_pos (Nat.le_of_dvd hx' hpx) hp.pos,?_,?_⟩
  · rw [sum_singleton,Nat.div_mul_cancel hpx]
  · intro y hy
    rw [mem_singleton.mp hy]
    exact ⟨hx',Nat.div_dvd_of_dvd hpx⟩

theorem criterion (σ : Perm (Fin n)) (hg : σ.partition.parts.gcd = 1) :
    ((∃ H : Subgroup (Perm (Fin n)), MulAction.IsPretransitive H (Fin n) ∧
      ¬ MulAction.IsPreprimitive H (Fin n) ∧ σ ∈ H) ↔
      ∃ D, CellPartition σ.partition.parts D) ∧
    ∀ D, CellPartition σ.partition.parts D → InBlocks σ (D.map Multiset.sum).gcd := by
  have hn : σ.partition.parts.sum = n := σ.partition.parts_sum.trans (Fintype.card_fin n)
  have hreal (D) (h : CellPartition σ.partition.parts D) :
      InBlocks σ (D.map Multiset.sum).gcd := by
    obtain ⟨hb,hlt,hc⟩ := cells_of_partition (fun _ hx => σ.partition.parts_pos hx) h
    exact realize_cells σ hb (hlt.trans_eq hn) h.1 hc
  refine ⟨⟨?_,?_⟩,hreal⟩
  · rintro ⟨H,ht,hi,hσ⟩
    obtain ⟨b,hb,hlt,_,D,hd,hc⟩ := block_partition ht hi hσ
    exact ⟨D,partition_of_cells hg hb (hlt.trans_eq hn.symm) hd hc⟩
  · rintro ⟨D,hD⟩
    obtain ⟨_,_,_,_,_,_,H,_,ht,hi,hσ,_⟩ := hreal D hD
    exact ⟨H,ht,hi,hσ⟩

end CoprimeThirds.Imprimitive
