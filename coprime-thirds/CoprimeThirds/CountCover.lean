module

public import CoprimeThirds.CoverLowerSparse

/-! # Missing sizes at the minimum covering number

A minimum cover gives one set satisfying the cardinality bound, the
restriction on each primitive partition, and the sparse sum bound.
-/

@[expose] public section
namespace CoprimeThirds.CoverLower
open Finset

variable {n : ℕ}

def Restricted (A : Finset (ZMod n)) : Prop :=
  ∀ x y z : ℕ, x+y+z = n → (x : ZMod n) ∈ A → (y : ZMod n) ∈ A →
    (z : ZMod n) ∈ A → Nat.Coprime (x.gcd y) n →
      Grouped n {x,y,z} ∨ PrimitiveThree n {x,y,z}

theorem restricted_missed [NeZero n] (classification : PrimitiveTypes)
    (hn : 36 < n) (ho : Odd n) {C : Finset (Subgroup (alternatingGroup (Fin n)))}
    (hC : NormalCover C) : Restricted (missed C) :=
  fun _ _ _ => restrict_three classification hn ho hC

theorem minimum_sparse [NeZero n] (classification : PrimitiveTypes)
    (hn : 36 < n) (ho : Odd n) :
    ∃ A : Finset (ZMod n), Symmetric A ∧ 0 ∉ A ∧ n + 1 ≤ #A + 2*gamma n ∧
      Restricted A ∧ #(triples A) ≤ 54 * n.sqrt * n := by
  obtain ⟨C,hC,hγ⟩ := minimum (n := n) (by omega)
  have ht := card_pos.mpr (transitive_nonempty ho hC)
  have h := size C
  exact ⟨missed C,symmetric C,zero_not_mem C,by omega,
    restricted_missed classification hn ho hC,sparse_count classification hn ho hC⟩

end CoprimeThirds.CoverLower
