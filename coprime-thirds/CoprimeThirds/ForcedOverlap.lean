module

public import CoprimeThirds.ForcedCycles

/-! # Reducing a support intersection to one point

Rudio's theorem separates two points by a translate of the exceptional
set. Of 145 successive powers fixing that set, at least one avoids every
possible intersection between the two small supports on the long cycle.
-/

@[expose] public section
namespace CoprimeThirds.Forced

open Equiv Equiv.Perm Finset MulAction
open scoped Pointwise Classical

variable {n : ℕ} {σ τ : Perm (Fin n)} {H : Subgroup (Perm (Fin n))}
    {S U V : Finset (Fin n)}

private lemma Rotation.avoid (h : Rotation σ S 3) (hn : 441 ≤ n)
    (hu : #U ≤ 12) (hv : #V ≤ 12) :
    ∃ k : ℕ, ∀ x ∈ V, x ∈ S → (σ ^ (3*k)) x ∉ U := by
  let bad := fun x : Fin n => (range 145).filter fun k => (σ ^ (3*k)) x ∈ U
  have hc : #((V ∩ S).biUnion bad) ≤ 144 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _x ∈ V ∩ S, (12 : ℕ) := by
        apply sum_le_sum
        intro x hx
        refine le_trans ?_ hu
        apply card_le_card_of_injOn (fun k => (σ ^ (3*k)) x)
        · exact fun _ hk => (mem_filter.mp hk).2
        · exact (h.inj (by decide) (mem_inter.mp hx).2
            (show 3*145 ≤ #S by rw [h.size]; omega)).mono (filter_subset _ _)
      _ = #(V ∩ S) * 12 := by simp
      _ ≤ 144 := Nat.mul_le_mul ((card_le_card inter_subset_left).trans hv) le_rfl
  obtain ⟨k,hk,hs⟩ := exists_mem_notMem_of_card_lt_card (s := (V ∩ S).biUnion bad)
    (t := range 145) (by rw [card_range]; omega)
  exact ⟨k,fun x hx hs' hu' => hs (mem_biUnion.mpr
    ⟨x,mem_inter.mpr ⟨hx,hs'⟩,mem_filter.mpr ⟨hk,hu'⟩⟩)⟩

private lemma Rotation.shrink (h : Rotation σ S 3) (hn : 441 ≤ n)
    (hu : #U ≤ 12) (hv : #V ≤ 12)
    {a b : Fin n} (ha : a ∈ U ∩ V) (hb : b ∈ U ∩ V) (has : a ∉ S) (hbs : b ∈ S) :
    ∃ k : ℕ, let W := U ∩ V.map (σ ^ (3*k)).toEmbedding
             W.Nonempty ∧ #W < #(U ∩ V) := by
  obtain ⟨k,hk⟩ := h.avoid hn hu hv
  let W := U ∩ V.map (σ ^ (3*k)).toEmbedding
  have hs (x) (hx : x ∈ W) : x ∈ U ∩ V ∧ x ∉ S := by
    obtain ⟨hu,hv⟩ := mem_inter.mp hx
    obtain ⟨y,hy,he⟩ := mem_map.mp hv
    change (σ ^ (3*k)) y = x at he
    have hy' : y ∉ S := fun hy' => hk y hy hy' (he.symm ▸ hu)
    rw [h.fixed hy'] at he
    subst x
    exact ⟨mem_inter.mpr ⟨hu,hy⟩,hy'⟩
  refine ⟨k,⟨a,mem_inter.mpr ⟨(mem_inter.mp ha).1,mem_map.mpr
      ⟨a,(mem_inter.mp ha).2,h.fixed has k⟩⟩⟩,?_⟩
  exact card_lt_card ((ssubset_iff_of_subset (show W ⊆ U ∩ V from fun x hx => (hs x hx).1)).mpr
    ⟨b,hb,fun hx => (hs b hx).2 hbs⟩)

private def Small (H : Subgroup (Perm (Fin n))) (U : Finset (Fin n)) : Prop :=
  #U ≤ 12 ∧ ∃ g ∈ H, g.supportFinset = U

private lemma Small.conj (hu : Small H U) (hg : σ ∈ H) : Small H (U.map σ.toEmbedding) := by
  obtain ⟨hc,g,hg',rfl⟩ := hu
  exact ⟨by rw [card_map]; exact hc,_,H.mul_mem (H.mul_mem hg hg') (H.inv_mem hg),
    supportFinset_conj⟩

lemma singleton_inter (hp : IsPreprimitive H (Fin n)) (hn : 441 ≤ n)
    (hs : σ ∈ H) (h : Rotation σ S 3)
    (ht : τ ∈ H) (hne : τ.supportFinset.Nonempty) (hc : #τ.supportFinset ≤ 12) :
    ∃ u ∈ H, ∃ v ∈ H, #(u.supportFinset ∩ v.supportFinset) = 1 := by
  let T := univ.filter fun w : Finset (Fin n) × Finset (Fin n) =>
    Small H w.1 ∧ Small H w.2 ∧ (w.1 ∩ w.2).Nonempty
  have hi : T.Nonempty := by
    have ht' : Small H τ.supportFinset := ⟨hc,τ,ht,rfl⟩
    exact ⟨(τ.supportFinset,τ.supportFinset),mem_filter.mpr
      ⟨mem_univ _,ht',ht',by simpa using hne⟩⟩
  obtain ⟨⟨U,V⟩,hm,hmin⟩ := exists_min_image T (fun w => #(w.1 ∩ w.2)) hi
  obtain ⟨hu,hv,hpos⟩ : Small H U ∧ Small H V ∧ (U ∩ V).Nonempty := (mem_filter.mp hm).2
  obtain ⟨u,hu',heu⟩ := hu.2
  obtain ⟨v,hv',hev⟩ := hv.2
  refine ⟨u,hu',v,hv',?_⟩
  rw [heu,hev]
  by_contra he
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp
    (show 1 < #(U ∩ V) by have := card_pos.mpr hpos; omega)
  have hne' : (↑Sᶜ : Set (Fin n)).Nonempty := by
    rw [coe_nonempty,← card_pos,card_compl,Fintype.card_fin,h.size]
    omega
  have hne'' : (↑Sᶜ : Set (Fin n)) ≠ Set.univ := by
    intro he'
    have he'' := congrArg Finset.card (coe_eq_univ.mp he')
    rw [card_compl,h.size,card_univ,Fintype.card_fin] at he''
    omega
  obtain ⟨g,hga,hgb⟩ := IsPreprimitive.exists_mem_smul_and_notMem_smul
    (G := H) (Set.toFinite _) hne' hne'' hab
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hga hgb
  let p : Perm (Fin n) := ↑(g⁻¹)
  have hpa : p a ∉ S := mem_compl.mp hga
  have hpb : p b ∈ S := by
    by_contra he'
    exact hgb (mem_compl.mpr he')
  have hm' (x : Fin n) (hx : x ∈ U ∩ V) :
      p x ∈ U.map p.toEmbedding ∩ V.map p.toEmbedding := by
    rw [← map_inter]
    exact mem_map.mpr ⟨x,hx,rfl⟩
  have hpu := hu.conj (show p ∈ H from (g⁻¹).property)
  have hpv := hv.conj (show p ∈ H from (g⁻¹).property)
  obtain ⟨k,hnew,hlt⟩ := h.shrink hn hpu.1 hpv.1 (hm' a ha) (hm' b hb) hpa hpb
  rw [← map_inter,card_map] at hlt
  exact (Nat.not_le.mpr hlt) (hmin (_,_) (mem_filter.mpr
    ⟨mem_univ _,hpu,hpv.conj (H.pow_mem hs (3*k)),hnew⟩))

end CoprimeThirds.Forced
