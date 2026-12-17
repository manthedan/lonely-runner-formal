module

public import CoprimeThirds.CoverLowerOrbits
public import CoprimeThirds.Types
public import CoprimeThirds.ThreeCells

/-! # The normal-cover reduction at odd degree

A partition with three missing sizes can only be covered by a
transitive member. Coprime such partitions are then constrained by the
block decomposition or the primitive cycle classification.
-/

@[expose] public section
namespace CoprimeThirds
open Equiv Finset
open scoped Classical

namespace CoverLower
variable {n : ℕ} [NeZero n] {C : Finset (Subgroup (alternatingGroup (Fin n)))}

lemma force_transitive (ho : Odd n) (hC : NormalCover C)
    {s : Multiset ℕ} (hs : s.sum = n) (hc : s.card = 3)
    (hm : ∀ i ∈ s, (i : ZMod n) ∈ missed C) :
    ∃ H ∈ transitive C, ∃ σ ∈ ambient H, σ.partition.parts = s := by
  have hp : ∀ i ∈ s, 0 < i := by
    intro i hi
    by_contra! h
    have he := hm _ hi
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero] at he
    exact zero_not_mem C he
  obtain ⟨H,hH,σ,hσ,hparts⟩ := covered ho hC hs hp (by rw [hc]; decide)
  refine ⟨H,mem_filter.mpr ⟨hH,?_⟩,σ,hσ,hparts⟩
  by_contra ht
  obtain ⟨a,b,he,ha,hb,hpa,hpb⟩ := orbit_parts ht hσ
  have he' := hparts.symm.trans he
  rw [he',Multiset.card_add] at hc
  have hbad (i : ℕ) (hi : i ∈ a+b) (hi' : (i:ZMod n) ∈ pair H) : False := by
    have hx := hm i (he'.symm ▸ hi)
    exact (mem_sdiff.mp hx).2 (mem_insert.mpr (.inr (mem_biUnion.mpr
      ⟨H,mem_filter.mpr ⟨hH,ht⟩,hi'⟩)))
  rcases (show a.card = 1 ∨ b.card = 1 by omega) with ha'|hb'
  · obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp ha'
    rw [hx,Multiset.sum_singleton] at ha
    exact hbad x (Multiset.mem_add.mpr (.inl (by rw [hx]; simp)))
      (mem_insert.mpr (.inl (congrArg _ ha)))
  · obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp hb'
    rw [hx,Multiset.sum_singleton] at hb
    refine hbad x (Multiset.mem_add.mpr (.inr (by rw [hx]; simp))) ?_
    apply mem_insert.mpr
    right
    rw [mem_singleton,hb,Nat.cast_sub (points_lt ht).le,ZMod.natCast_self,zero_sub]

/-- Every selected three-part composition of n is covered by a transitive
permutation subgroup, even without the coprimality condition. -/
lemma realize_three (ho : Odd n) (hC : NormalCover C)
    {x y z : ℕ} (hs : x+y+z = n)
    (hx : (x : ZMod n) ∈ missed C) (hy : (y : ZMod n) ∈ missed C)
    (hz : (z : ZMod n) ∈ missed C) :
    ∃ H ∈ transitive C, ∃ σ ∈ ambient H, σ.partition.parts = {x,y,z} := by
  apply force_transitive ho hC
  · simpa [add_assoc] using hs
  · simp
  · simpa using And.intro hx (And.intro hy hz)

lemma restrict_three (classification : PrimitiveTypes) (hn : 36 < n)
    (ho : Odd n) (hC : NormalCover C)
    {x y z : ℕ} (hs : x+y+z = n)
    (hx : (x : ZMod n) ∈ missed C) (hy : (y : ZMod n) ∈ missed C)
    (hz : (z : ZMod n) ∈ missed C) (hc : Nat.Coprime (x.gcd y) n) :
    Grouped n {x,y,z} ∨ PrimitiveThree n {x,y,z} := by
  obtain ⟨H,hH,σ,hσ,hparts⟩ := realize_three ho hC hs hx hy hz
  obtain ⟨hH,ht⟩ := mem_filter.mp hH
  by_cases hp : MulAction.IsPreprimitive (ambient H) (Fin n)
  · have ht := (classification n hn (ambient H) hp (proper (hC.1 H hH)) σ hσ).2 x y z hparts hc
    exact Or.inr (hparts ▸ ht)
  · have ht' : Grouped n σ.partition.parts := imprimitive_three ht hp hσ hparts hc
    exact Or.inl (hparts ▸ ht')

omit [NeZero n] in
/-- The infimum defining the covering number is attained in degree at
least four. Cyclic subgroups already form a cover. -/
lemma minimum (hn : 4 ≤ n) :
    ∃ C : Finset (Subgroup (alternatingGroup (Fin n))), NormalCover C ∧ #C = gamma n := by
  classical
  let C := (univ : Finset (alternatingGroup (Fin n))).image Subgroup.zpowers
  have hc : NormalCover C := by
    constructor
    · intro H hH htop
      obtain ⟨σ,_,rfl⟩ := mem_image.mp hH
      have hcy := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ,htop⟩
      have hle := alternatingGroup.isCyclic_iff_card_le_three.mp hcy
      rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hle
      omega
    · intro σ
      exact ⟨_,mem_image_of_mem Subgroup.zpowers (mem_univ σ),1,
        by simp⟩
  exact Nat.sInf_mem (s := {k : ℕ | ∃ D : Finset (Subgroup (alternatingGroup (Fin n))),
    NormalCover D ∧ #D = k}) ⟨#C,C,hc,rfl⟩

end CoverLower

open CoverLower

theorem cover_lower (classification : PrimitiveTypes) {n : ℕ} [NeZero n]
    (hn : 36 < n) (ho : Odd n) {C : Finset (Subgroup (alternatingGroup (Fin n)))}
    (hC : NormalCover C) :
    ∃ A : Finset (ZMod n), Symmetric A ∧ 0 ∉ A ∧ n + 1 ≤ A.card + 2*C.card ∧
      ∀ x y z : ℕ, x+y+z = n → (x : ZMod n) ∈ A → (y : ZMod n) ∈ A →
        (z : ZMod n) ∈ A → Nat.Coprime (x.gcd y) n →
        Grouped n {x,y,z} ∨ PrimitiveThree n {x,y,z} := by
  have ht := card_pos.mpr (transitive_nonempty ho hC)
  have h := size C
  exact ⟨missed C,symmetric C,zero_not_mem C,by omega,
    fun _ _ _ => restrict_three classification hn ho hC⟩

theorem gamma_lower (classification : PrimitiveTypes) {n : ℕ} [NeZero n]
    (hn : 36 < n) (ho : Odd n) :
    ∃ A : Finset (ZMod n), Symmetric A ∧ 0 ∉ A ∧ n + 1 ≤ A.card + 2*gamma n ∧
      ∀ x y z : ℕ, x+y+z = n → (x : ZMod n) ∈ A → (y : ZMod n) ∈ A →
        (z : ZMod n) ∈ A → Nat.Coprime (x.gcd y) n →
        Grouped n {x,y,z} ∨ PrimitiveThree n {x,y,z} := by
  obtain ⟨C,hC,hγ⟩ := minimum (n := n) (by omega)
  rw [← hγ]
  exact cover_lower classification hn ho hC

end CoprimeThirds
