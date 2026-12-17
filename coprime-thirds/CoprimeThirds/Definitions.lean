module

public import Mathlib

open Filter Equiv Finset

@[expose] public section

namespace CoprimeThirds

def Symmetric {n : ℕ} (A : Finset (ZMod n)) : Prop := ∀ x ∈ A, -x ∈ A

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

def Imprimitive.Cell (b : ℕ) (s : Multiset ℕ) : Prop :=
  ∃ u : ℕ, 0 < u ∧ s.sum = u * b ∧ ∀ a ∈ s, 0 < a ∧ u ∣ a

def NormalCover {G : Type*} [Group G] (C : Finset (Subgroup G)) : Prop :=
  (∀ H ∈ C, H ≠ ⊤) ∧ ∀ x : G, ∃ H ∈ C, ∃ g : G, g * x * g⁻¹ ∈ H

noncomputable def gamma (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Subgroup (alternatingGroup (Fin n))), NormalCover C ∧ C.card = k}

end CoprimeThirds
