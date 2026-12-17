module

public import Mathlib

open Filter Equiv Finset

@[expose] public section

namespace CoprimeThirds

def triples {n : ℕ} (A : Finset (ZMod n)) : Finset (ZMod n × ZMod n) :=
  (A ×ˢ A).filter fun (x,y) => x+y ∈ A ∧ Nat.Coprime (x.val.gcd y.val) n

def Free {n : ℕ} (A : Finset (ZMod n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x+y ∈ A → ¬ Nat.Coprime (x.val.gcd y.val) n

def oddPrimes (n : ℕ) := n.primeFactors.erase 2
def multiples (n p : ℕ) [NeZero n] := univ.filter fun x : ZMod n => p ∣ x.val

def nineSet (n : ℕ) [NeZero n] (u : ZMod 9) :=
  univ.filter fun x : ZMod n => (x.val : ZMod 9) ∈ ({3, -3, u, -u} : Finset (ZMod 9))

def Listed {n : ℕ} [NeZero n] (A : Finset (ZMod n)) : Prop :=
  if 2 ∣ n then
    if h : (oddPrimes n).Nonempty then
      A = multiples n 2 ∪ multiples n ((oddPrimes n).min' h)
    else A = multiples n 2 ∨ A = univ \ multiples n 2
  else if 15 ∣ n then A = multiples n 3 ∪ multiples n 5
  else if 9 ∣ n then ∃ u : ZMod 9, ¬ 3 ∣ u.val ∧ A = nineSet n u
  else if n = 3 then A.card = 1
  else A = multiples n 3 ∪ multiples n (n / 3).minFac

def bound (n : ℕ) : ℕ :=
  if 2 ∣ n then
    if h : (oddPrimes n).Nonempty then n / 2 + n / (2 * (oddPrimes n).min' h)
    else n / 2
  else if 15 ∣ n then n / 3 + 2 * (n / 15)
  else if 9 ∣ n then 4 * (n / 9)
  else if n = 3 then 1
  else if 3 ∣ n then n / 3 + 2 * (n / (3 * (n / 3).minFac))
  else 0

theorem coprime_thirds_max (n : ℕ) [NeZero n] (h : 2 ∣ n ∨ 3 ∣ n) :
    IsGreatest {k : ℕ | ∃ A : Finset (ZMod n), Free A ∧ A.card = k}
      (bound n) := by sorry

theorem coprime_thirds_maximizers (n : ℕ) [NeZero n] (h : 2 ∣ n ∨ 3 ∣ n)
    (A : Finset (ZMod n)) :
    Free A ∧ A.card = bound n ↔ Listed A := by sorry

theorem coprime_thirds_stability (ε : ℝ) (hε : 0 < ε) (K : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (n : ℕ) [NeZero n],
      N ≤ n → 3 < n → Odd n → 3 ∣ n → ∀ A : Finset (ZMod n),
      ((triples A).card : ℝ) ≤ δ * n^2 →
      (A.card : ℝ) ≤ bound n + ε * n ∧
      ((9 ∣ n ∨ 15 ∣ n ∨ (n / 3).minFac ≤ K) → (bound n : ℝ) ≤ A.card + δ * n →
        ∃ S : Finset (ZMod n), Listed S ∧
          ((A \ S).card : ℝ) + (S \ A).card ≤ ε * n) := by sorry

/-- The full stabilizer of a partition into blocks of size b. -/
def InBlocks {n : ℕ} (σ : Perm (Fin n)) (b : ℕ) : Prop :=
  1 < b ∧ b < n ∧ ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (f : Fin n → β)
    (H : Subgroup (Perm (Fin n))), (∀ i, (Finset.univ.filter fun x => f x = i).card = b) ∧
    MulAction.IsPretransitive H (Fin n) ∧ ¬ MulAction.IsPreprimitive H (Fin n) ∧ σ ∈ H ∧
    ∀ τ, τ ∈ H ↔ ∀ x y, (f (τ x) = f (τ y) ↔ f x = f y)

def CellPartition (s : Multiset ℕ) (D : Multiset (Multiset ℕ)) : Prop :=
  D.join = s ∧ 1 < D.card ∧ D.card < s.card ∧
    ∀ t ∈ D, 0 < t.card ∧ ∀ x ∈ t, t.sum / (D.map Multiset.sum).gcd ∣ x

theorem imprimitive_common_divisor {n p : ℕ} (σ : Perm (Fin n))
    (hk : 1 < σ.partition.parts.card) (hp : p.Prime)
    (hd : p ∣ σ.partition.parts.gcd) : InBlocks σ p := by sorry

theorem imprimitive_criterion {n : ℕ} (σ : Perm (Fin n))
    (hg : σ.partition.parts.gcd = 1) :
    ((∃ H : Subgroup (Perm (Fin n)), MulAction.IsPretransitive H (Fin n) ∧
      ¬ MulAction.IsPreprimitive H (Fin n) ∧ σ ∈ H) ↔
      ∃ D, CellPartition σ.partition.parts D) ∧
    ∀ D, CellPartition σ.partition.parts D → InBlocks σ (D.map Multiset.sum).gcd := by sorry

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

def NormalCover {G : Type*} [Group G] (C : Finset (Subgroup G)) : Prop :=
  (∀ H ∈ C, H ≠ ⊤) ∧ ∀ x : G, ∃ H ∈ C, ∃ g : G, g * x * g⁻¹ ∈ H

noncomputable def gamma (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Subgroup (alternatingGroup (Fin n))), NormalCover C ∧ C.card = k}

theorem alternating_gamma_nine (classification : PrimitiveTypes) :
    ∀ᶠ n : ℕ in atTop, Odd n → 9 ∣ n → ¬ 5 ∣ n →
      gamma n = (5 * n + 9) / 18 := by sorry

theorem alternating_gamma_three_q (classification : PrimitiveTypes)
    (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q) :
    ∀ᶠ n : ℕ in atTop, Odd n → 3 ∣ n → q ∣ n →
      (∀ p ∈ n.primeFactors.erase 3, q ≤ p) → (q = 5 ∨ ¬ 9 ∣ n) →
      gamma n = n / 3 - n / (3*q) + 2 := by sorry

end CoprimeThirds
