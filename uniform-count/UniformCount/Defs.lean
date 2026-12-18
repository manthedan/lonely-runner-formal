module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-! The Davenport constant in rank three. -/

@[expose] public section
namespace UniformCount

/-- Select a nonempty set of positions, counting equal entries separately. -/
def HasNonemptyZeroSum {G : Type} [AddCommMonoid G] {r : ℕ} (a : Fin r → G) : Prop :=
  ∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = 0

/-- Least forcing length. The infimum of the empty set in ℕ is zero. -/
noncomputable def davenport (G : Type) [AddCommGroup G] : ℕ :=
  sInf {r : ℕ | ∀ a : Fin r → G, HasNonemptyZeroSum a}

/-- The threshold above which a tuple attains at least m kernel marks, or contains a nonempty zero sum. -/
def CountAt (n m : ℕ) (ε : ℝ) : Prop :=
  ∀ (q : ℕ), 1 ≤ q → m ≤ q → ∀ (G : Type) [AddCommGroup G] [Finite G]
    (ι : ZMod q →+ G) (π : G →+ ZMod n × ZMod n × ZMod n),
    Function.Injective ι → Function.Surjective π → π.ker = ι.range →
    ∀ (r : ℕ) (a : Fin r → G), (m + 2 + ε) * n < (r : ℝ) →
    HasNonemptyZeroSum a ∨
      ∃ A : Finset (ZMod q), m ≤ A.card ∧
        ∀ c ∈ A, ∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c

/-- Exclusion of the residual configurations in the projection argument. -/
def ProjectionCase (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (p k : ℕ), p.Prime → N ≤ p^k →
    let n := p^k
    ∀ (q : ℕ), m ≤ q → q ≠ p → ∀ (G : Type) [AddCommGroup G] [Finite G]
      (ι : ZMod q →+ G) (π : G →+ ZMod n × ZMod n × ZMod n),
      Function.Injective ι → Function.Surjective π → π.ker = ι.range →
      ∀ (r : ℕ) (a : Fin r → G), (m + 2 + ε) * n < (r : ℝ) →
      (∀ s : Finset (Fin r), s.Nonempty → ∑ i ∈ s, π (a i) = 0 →
        (1 + ε/2) * n < (s.card : ℝ)) →
      ∀ A : Finset (ZMod q), A.card = m-1 → 0 ∉ A →
      (∀ x, (∀ c ∈ A, c + x ∈ A) → x = 0) →
      (∀ c, (∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c) → c ∈ A) →
      (∀ U : Finset (Fin r), (r : ℝ) - U.card ≤ (1 + ε/2) * n →
        ∀ c ∈ A, ∃ s ⊆ U, s.Nonempty ∧ ∑ i ∈ s, a i = ι c) → False

/-- Exclusion after the first projection. The loss tolerance 1/L is chosen
before the row bound B. The threshold may depend on both, but never on q. -/
def RowCase (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 1 ≤ L ∧ ∀ B : ℕ, 2 ≤ B →
    ∃ N : ℕ, ∀ (p k : ℕ), p.Prime → N ≤ p^k →
    let n := p^k
    ∀ (q : ℕ), m ≤ q → q ≠ p → ∀ (G : Type) [AddCommGroup G] [Finite G]
      (ι : ZMod q →+ G) (π : G →+ ZMod n × ZMod n × ZMod n),
      Function.Injective ι → Function.Surjective π → π.ker = ι.range →
      ∀ (r : ℕ) (a : Fin r → G), (m + 2 + ε) * n < (r : ℝ) →
      (∀ s : Finset (Fin r), s.Nonempty → ∑ i ∈ s, π (a i) = 0 →
        (1 + ε/2) * n < (s.card : ℝ)) →
      ∀ A : Finset (ZMod q), A.card = m-1 → 0 ∉ A →
      (∀ x, (∀ c ∈ A, c + x ∈ A) → x = 0) →
      (∀ c, (∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c) → c ∈ A) →
      (∀ U : Finset (Fin r), (r : ℝ) - U.card ≤ (1 + ε/2) * n →
        ∀ c ∈ A, ∃ s ⊆ U, s.Nonempty ∧ ∑ i ∈ s, a i = ι c) →
      ∀ S : Finset (Fin r), L*(r-S.card) ≤ r →
      ∀ f : ZMod n × ZMod n × ZMod n →+ ZMod n, n ≤ B * Nat.card f.range →
        (∀ i ∈ S, ∃ t : ℤ, f (π (a i)) = t ∧ t.natAbs ≤ B) → False

/-- Exclusion after two independent rows. The denominator L precedes the
height and kernel bound B. The loss is measured in units of n. -/
def PlaneCase (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 1 ≤ L ∧ ∀ B : ℕ, 2 ≤ B →
    ∃ N : ℕ, ∀ (p k : ℕ), p.Prime → N ≤ p^k →
    let n := p^k
    ∀ (q : ℕ), m ≤ q → q ≠ p → ∀ (G : Type) [AddCommGroup G] [Finite G]
      (ι : ZMod q →+ G) (π : G →+ ZMod n × ZMod n × ZMod n),
      Function.Injective ι → Function.Surjective π → π.ker = ι.range →
      ∀ (r : ℕ) (a : Fin r → G), (m + 2 + ε) * n < (r : ℝ) →
      (∀ s : Finset (Fin r), s.Nonempty → ∑ i ∈ s, π (a i) = 0 →
        (1 + ε/2) * n < (s.card : ℝ)) →
      ∀ A : Finset (ZMod q), A.card = m-1 → 0 ∉ A →
      (∀ x, (∀ c ∈ A, c + x ∈ A) → x = 0) →
      (∀ c, (∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c) → c ∈ A) →
      (∀ U : Finset (Fin r), (r : ℝ) - U.card ≤ (1 + ε/2) * n →
        ∀ c ∈ A, ∃ s ⊆ U, s.Nonempty ∧ ∑ i ∈ s, a i = ι c) →
      ∀ S : Finset (Fin r), L*(r-S.card) ≤ n →
      ∀ f g : ZMod n × ZMod n × ZMod n →+ ZMod n, Nat.card (f.prod g).ker ≤ B*n →
        (∀ i ∈ S, ∃ x y : ℤ, f (π (a i)) = x ∧ g (π (a i)) = y ∧
          x.natAbs ≤ B ∧ y.natAbs ≤ B) → False

/-- The needed special case of supported cyclic selection. Zero weights
may be ignored and a zero column of positive weight gives the origin.
The index subtype S enforces support on the integer witness. -/
def Columns.Selection (m : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (y : I → Fin 3 → ℤ) (w : I → ℝ),
    (∀ i, 0 ≤ w i) → (m:ℝ)+2 < ∑ i, w i →
    ∀ q : ℕ, m ≤ q → ∀ (c : I → ZMod q) (A : Finset (ZMod q)), A.card < m → 0 ∉ A →
    ∃ S : Finset I, S.Nonempty ∧ ∃ (z : S → ℤ) (t : S → ℝ),
      (∀ i, 0 < t i ∧ t i < w i) ∧
      (∀ j, ∑ i, t i * y i j = ↑(∑ i : S, z i * y i j : ℤ)) ∧
      (∑ i : S, z i • c i) ∉ A

/-- Supported selection on at most eight pairwise nonparallel columns,
with rational weights and exactly m-1 permitted nonzero marks.
At m = 3 only the group of order three is needed. -/
def Columns.BoundedSelection (m : ℕ) : Prop :=
  ∀ E : Finset (Fin 3 → ℤ), E.card ≤ 8 →
    (E.card = 8 → ∃ i : E, ∃ z : E → ℤ, ∀ l, 2 * (∑ j : E, z j * j.val l) = i.val l) →
    (E.card = 8 → ∃ i j : E, i ≠ j ∧ ∃ z : E → ℤ, ∀ l, 2 * (∑ k : E, z k * k.val l) = i.val l + j.val l) →
    (∀ i j : E, i ≠ j → ∃ r s, i.val r*j.val s ≠ i.val s*j.val r) →
    ∀ w : E → ℝ, (∀ i, 0 < w i ∧ w i < 1) →
    (∃ N : ℕ, 0 < N ∧ ∀ i, ∃ n : ℕ, w i = n/(N:ℝ)) → (m:ℝ)+2 < ∑ i, w i →
    (E.card = 8 → ∃ i j : E, i ≠ j ∧ w i+w j ≤ 1) →
    ∀ q : ℕ, m ≤ q → (m = 3 → q = 3) →
    (q.Prime → ∃ i j : E, i ≠ j ∧ ∃ (a b : ℤ) (z : E → ℤ), ¬(q:ℤ) ∣ a ∧
      a • i.val + b • j.val = (q:ℤ) • (∑ l, z l • l.val)) →
    ∀ (c : E → ZMod q) (A : Finset (ZMod q)), A.card+1 = m → 0 ∉ A →
    (∀ z : E → ℤ, ∑ i, z i • i.val = 0 → ∑ i, z i • c i = 0) →
    ∃ S : Finset E, S.Nonempty ∧ ∃ (z : S → ℤ) (t : S → ℝ),
      (∀ i, 0 < t i ∧ t i < w i) ∧
      (∀ j, ∑ i : S, t i * i.val.val j = ↑(∑ i : S, z i * i.val.val j : ℤ)) ∧
      (∑ i : S, z i • c i) ∉ A

/-- The class labels in G/K respect all integer relations of the columns.
The final condition tests every integral representation of every site
in the contracted box. In particular it tests all lifts of a coset. -/
def PlanarData {P G : Type} [AddCommGroup G] {n q : ℕ} (L B : ℕ)
    (a : P → G) (ι : ZMod q →+ G) (π : G →+ ZMod n × ZMod n × ZMod n)
    (A : Finset (ZMod q)) (S : Finset P)
    (F : ZMod n × ZMod n × ZMod n →+ ZMod n × ZMod n) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (tag : P → I) (y : I → Fin 2 → ℤ),
    Function.Injective y ∧ (∀ i j, (y i j).natAbs ≤ B) ∧
    (∀ p ∈ S, F (π (a p)) = ((y (tag p) 0 : ZMod n), (y (tag p) 1 : ZMod n))) ∧
    ∃ (K : AddSubgroup G) (c : I → G ⧸ K), K.map π ≤ F.ker ∧
      (∀ p ∈ S, c (tag p) = QuotientAddGroup.mk' K (a p)) ∧
      (∀ z : I → ℤ, ∑ i, z i • y i = 0 → ∑ i, z i • c i = 0) ∧
      let w (i : I) : ℝ := (S.filter fun p => tag p = i).card
      (∀ i, 0 < w i) ∧
      ∀ (z : I → ℤ) (t : I → ℝ),
        (∀ i, w i ≤ L*t i ∧ w i ≤ L*(w i-t i)) →
        (∀ j, ∑ i, t i * y i j = ↑(∑ i, z i * y i j : ℤ)) →
        ∀ x, ∑ i, z i • c i = QuotientAddGroup.mk' K (ι x) → x ∈ A

/-- The remaining planar exclusion. Choose the contraction and loss
before the height bound. The two tests together cost at most 2n/L. -/
def PlanarCase (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 4 ≤ L ∧ 4 ≤ ε*L ∧ ∀ B : ℕ, 2 ≤ B →
    ∃ N : ℕ, ∀ (p k : ℕ), p.Prime → N ≤ p^k →
    let n := p^k
    ∀ (q : ℕ), m ≤ q → q ≠ p → ∀ (G : Type) [AddCommGroup G] [Finite G]
      (ι : ZMod q →+ G) (π : G →+ ZMod n × ZMod n × ZMod n),
      Function.Injective ι → Function.Surjective π → π.ker = ι.range →
      ∀ (r : ℕ) (a : Fin r → G), (m + 2 + ε) * n < (r : ℝ) →
      (∀ s : Finset (Fin r), s.Nonempty → ∑ i ∈ s, π (a i) = 0 →
        (1 + ε/2) * n < (s.card : ℝ)) →
      ∀ A : Finset (ZMod q), A.card = m-1 → 0 ∉ A →
      (∀ x, (∀ c ∈ A, c + x ∈ A) → x = 0) →
      (∀ c, (∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c) → c ∈ A) →
      (∀ U : Finset (Fin r), (r : ℝ) - U.card ≤ (1 + ε/2) * n →
        ∀ c ∈ A, ∃ s ⊆ U, s.Nonempty ∧ ∑ i ∈ s, a i = ι c) →
      ∀ S : Finset (Fin r), L*(r-S.card) ≤ 2*n →
      ∀ F : ZMod n × ZMod n × ZMod n →+ ZMod n × ZMod n,
        Nat.card F.ker ≤ B*n → PlanarData L B a ι π A S F → False

end UniformCount
