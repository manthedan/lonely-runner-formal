module

public import OddCubes.Definitions

public section

open Equiv Finset MulAction

namespace OddCubes

/-- A finite noncyclic group is covered by its cyclic subgroups. -/
theorem gamma_attained_of_not_isCyclic (G : Type*) [Group G] [Finite G] (hG : ¬ IsCyclic G) :
    ∃ C : Finset (Subgroup G), NormalCover C ∧ C.card = gamma G := by
  classical
  let := Fintype.ofFinite G
  let C : Finset (Subgroup G) := univ.image Subgroup.zpowers
  have hC : NormalCover C := by
    constructor
    · intro H hH htop
      obtain ⟨x, _, rfl⟩ := mem_image.mp hH
      exact hG (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop⟩)
    · intro x
      refine ⟨Subgroup.zpowers x, mem_image_of_mem _ (mem_univ x), 1, ?_⟩
      simp
  let sizes := {k : ℕ | ∃ B : Finset (Subgroup G), NormalCover B ∧ B.card = k}
  exact Nat.sInf_mem (s := sizes) ⟨C.card, C, hC, rfl⟩

/-- Two transpositions meeting in one point do not commute. -/
theorem not_isCyclic_perm (n : ℕ) (hn : 3 ≤ n) : ¬ IsCyclic (Perm (Fin n)) := by
  intro h
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hac : a ≠ c := by simp [a, c]
  have hbc : b ≠ c := by simp [b, c]
  have he := congrArg (fun p : Perm (Fin n) => p a) (mul_comm' (swap a b) (swap b c))
  simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hab hac, swap_apply_left] at he
  exact hbc he

/-- In degree at least three the minimum defining `gamma` is attained. -/
theorem gamma_perm_attained (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : Finset (Subgroup (Perm (Fin n))), NormalCover C ∧ C.card = gamma (Perm (Fin n)) :=
  gamma_attained_of_not_isCyclic _ (not_isCyclic_perm n hn)

variable {n : ℕ}

/-- Choose a single orbit for each intransitive subgroup. -/
private theorem exists_invariant_set (H : Subgroup (Perm (Fin n))) :
    ∃ S : Finset (Fin n), ¬ IsPretransitive H (Fin n) →
      0 < S.card ∧ S.card < n ∧ ∀ σ ∈ H, ∀ i, σ i ∈ S ↔ i ∈ S := by
  classical
  by_cases hn : 0 < n
  · let a : Fin n := ⟨0, hn⟩
    refine ⟨(orbit H a).toFinset, fun hH => ⟨?_, ?_, ?_⟩⟩
    · exact card_pos.mpr ⟨a, Set.mem_toFinset.mpr (mem_orbit_self _)⟩
    · have hne : (orbit H a).toFinset ≠ univ :=
        fun h => hH ((isPretransitive_iff_orbit_eq_univ a).mpr (Set.toFinset_eq_univ.mp h))
      simpa using (card_lt_iff_ne_univ _).mpr hne
    · intro σ hσ i
      simp only [Set.mem_toFinset]
      let g : H := ⟨σ, hσ⟩
      change g • i ∈ orbit H a ↔ i ∈ orbit H a
      simp only [mem_orbit_iff]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨g * k, mul_smul g k a⟩
  · refine ⟨∅, fun hH => (hH ⟨fun i _ => ?_⟩).elim⟩
    exact (hn (Nat.zero_le _ |>.trans_lt i.isLt)).elim

/-- Remove the size of one orbit and its complement per intransitive subgroup.
The same count works for any finite family, without maximality assumptions. -/
theorem exists_symmetric_avoiding (C : Finset (Subgroup (Perm (Fin n)))) :
    ∃ X : Finset ℕ, Symmetric n X ∧ n ≤ 2 * C.card + X.card + 1 ∧
      ∀ H ∈ C, ¬ IsPretransitive H (Fin n) →
        ∃ S : Finset (Fin n), 0 < S.card ∧ S.card < n ∧ S.card ∉ X ∧
          ∀ σ ∈ H, ∀ i, σ i ∈ S ↔ i ∈ S := by
  classical
  choose S hS using exists_invariant_set (n := n)
  let D := C.image fun H => (S H).card
  let K := D ∪ D.image (fun k => n - k)
  let X := Ioo 0 n \ K
  refine ⟨X, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, hxK⟩ := mem_sdiff.mp hx
    obtain ⟨hpos, hlt⟩ := mem_Ioo.mp hx
    refine ⟨hpos, hlt, mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    intro h
    apply hxK
    rcases mem_union.mp h with h | h
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨n - x, h, by omega⟩))
    · obtain ⟨k, hk, he⟩ := mem_image.mp h
      have : k = x := by omega
      exact mem_union.mpr (.inl (this ▸ hk))
  · have hD : D.card ≤ C.card := card_image_le
    have hK : K.card ≤ D.card + D.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have hi : (Ioo 0 n ∩ K).card ≤ K.card := card_le_card inter_subset_right
    have hX : X.card + (Ioo 0 n ∩ K).card = n - 0 - 1 :=
      (card_sdiff_add_card_inter (Ioo 0 n) K).trans (Nat.card_Ioo _ _)
    omega
  · intro H hH hi
    obtain ⟨hpos, hlt, hfix⟩ := hS H hi
    refine ⟨S H, hpos, hlt, ?_, hfix⟩
    intro h
    exact (mem_sdiff.mp h).2 (mem_union.mpr (.inl (mem_image_of_mem _ hH)))

/-- Every nonempty proper invariant subset of `σ` has size in `X`. -/
@[expose] public def InvariantSizesIn (σ : Perm (Fin n)) (X : Finset ℕ) : Prop :=
  ∀ S : Finset (Fin n), 0 < S.card → S.card < n → (∀ i, σ i ∈ S ↔ i ∈ S) → S.card ∈ X

/-- Pulling an invariant set back along the conjugator preserves its size. -/
theorem InvariantSizesIn.conj {σ : Perm (Fin n)} {X : Finset ℕ}
    (hσ : InvariantSizesIn σ X) (g : Perm (Fin n)) : InvariantSizesIn (g * σ * g⁻¹) X := by
  intro S hp hl hfix
  let T := S.map g.symm.toEmbedding
  have hc : T.card = S.card := card_map _
  rw [← hc] at hp hl ⊢
  apply hσ T hp hl
  intro i
  simpa only [T, mem_map_equiv, symm_symm, Perm.mul_apply, Perm.inv_def, symm_apply_apply]
    using hfix (g i)

/-- A permutation whose invariant sizes lie in `X` avoids every conjugate of
every intransitive member of the family. -/
theorem exists_symmetric_avoiding_conjugates (C : Finset (Subgroup (Perm (Fin n)))) :
    ∃ X : Finset ℕ, Symmetric n X ∧ n ≤ 2 * C.card + X.card + 1 ∧
      ∀ σ : Perm (Fin n), InvariantSizesIn σ X →
        ∀ H ∈ C, ∀ g : Perm (Fin n), g * σ * g⁻¹ ∈ H → IsPretransitive H (Fin n) := by
  obtain ⟨X, hs, hc, hX⟩ := exists_symmetric_avoiding C
  refine ⟨X, hs, hc, ?_⟩
  intro σ hσ H hH g hg
  by_contra hin
  obtain ⟨S, hp, hl, hnot, hfix⟩ := hX H hH hin
  exact hnot (hσ.conj g S hp hl (hfix _ hg))

/-- A normal cover forces each permutation with these invariant sizes into a
proper transitive subgroup. -/
theorem NormalCover.exists_symmetric {C : Finset (Subgroup (Perm (Fin n)))} (hC : NormalCover C) :
    ∃ X : Finset ℕ, Symmetric n X ∧ n ≤ 2 * C.card + X.card + 1 ∧
      ∀ σ : Perm (Fin n), InvariantSizesIn σ X →
        ∃ H : Subgroup (Perm (Fin n)), H ≠ ⊤ ∧ IsPretransitive H (Fin n) ∧ σ ∈ H := by
  obtain ⟨X, hs, hc, hX⟩ := exists_symmetric_avoiding_conjugates C
  refine ⟨X, hs, hc, ?_⟩
  intro σ hσ
  obtain ⟨H, hH, g, hg⟩ := hC.2 σ
  have ht := hX σ hσ H hH g hg
  let K := H.comap (MulAut.conj g).toMonoidHom
  refine ⟨K, ?_, ?_, hg⟩
  · intro he
    apply hC.1 H hH
    apply (H.eq_top_iff').mpr
    intro x
    obtain ⟨y, rfl⟩ := (MulAut.conj g).surjective x
    exact K.eq_top_iff'.mp he y
  · constructor
    intro i j
    obtain ⟨k, hk⟩ := exists_smul_eq H (g i) (g j)
    let y := (MulAut.conj g).symm k.val
    have hy : y ∈ K := by
      change (MulAut.conj g) ((MulAut.conj g).symm k.val) ∈ H
      rw [MulEquiv.apply_symm_apply]
      exact k.property
    refine ⟨⟨y, hy⟩, ?_⟩
    change y i = j
    change k.val (g i) = g j at hk
    simp only [y, MulAut.conj_symm_apply, Perm.mul_apply, hk, Perm.inv_def, symm_apply_apply]

end OddCubes
