module

public import CoprimeThirds.Definitions

@[expose] public section
open Equiv
namespace CoprimeThirds

def Grouped (n : ℕ) (s : Multiset ℕ) : Prop :=
  ∃ c u v b : ℕ, s = {c,u,v} ∧ 1 < b ∧ b < n ∧ b ∣ n ∧ b ∣ c ∧
    (n-c)/b ∣ u ∧ (n-c)/b ∣ v

/-- The full stabilizer of a partition into blocks of size b. -/
def InBlocks {n : ℕ} (σ : Perm (Fin n)) (b : ℕ) : Prop :=
  1 < b ∧ b < n ∧ ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (f : Fin n → β)
    (H : Subgroup (Perm (Fin n))), (∀ i, (Finset.univ.filter fun x => f x = i).card = b) ∧
    MulAction.IsPretransitive H (Fin n) ∧ ¬ MulAction.IsPreprimitive H (Fin n) ∧ σ ∈ H ∧
    ∀ τ, τ ∈ H ↔ ∀ x y, (f (τ x) = f (τ y) ↔ f x = f y)

def CellPartition (s : Multiset ℕ) (D : Multiset (Multiset ℕ)) : Prop :=
  D.join = s ∧ 1 < D.card ∧ D.card < s.card ∧
    ∀ t ∈ D, 0 < t.card ∧ ∀ x ∈ t, t.sum / (D.map Multiset.sum).gcd ∣ x

def PrimitiveThree (n : ℕ) (s : Multiset ℕ) : Prop :=
  (IsPrimePow n ∧ Odd n ∧ s = {1,(n-1)/2,(n-1)/2}) ∨
  (∃ p : ℕ, p.Prime ∧ Odd p ∧ n = p^2 ∧ s = {1,p-1,p*(p-1)}) ∨
  (∃ q a b : ℕ, IsPrimePow q ∧ 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
    n = (q^(a+b)-1)/(q-1) ∧
    s = {(q^a-1)/(q-1),(q^b-1)/(q-1),(q^a-1)*(q^b-1)/(q-1)})

/-- Eberhard–Mellon Lemma 3.2, cases 1–5. Parts include fixed points. -/
def PrimitiveTypes : Prop :=
  ∀ n : ℕ, 36 < n → ∀ H : Subgroup (Perm (Fin n)),
    MulAction.IsPreprimitive H (Fin n) → ¬ alternatingGroup (Fin n) ≤ H →
    ∀ σ ∈ H,
      (∀ x y : ℕ, σ.partition.parts = {x,y} → x.Coprime y →
        (IsPrimePow n ∨ IsPrimePow (n-1)) ∧ σ.partition.parts = {1,n-1}) ∧
      (∀ x y z : ℕ, σ.partition.parts = {x,y,z} → Nat.Coprime (x.gcd y) n →
        PrimitiveThree n σ.partition.parts)

end CoprimeThirds
