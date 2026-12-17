module

public import Mathlib

@[expose] public section

namespace IntervalCubes

/-- Ordered positive generators with distinct nonempty subset sums in A. -/
def cubes (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ A ×ˢ A).filter fun (x, y, z) =>
    0 < x ∧ 0 < y ∧ 0 < z ∧ x + y ∈ A ∧ x + z ∈ A ∧ y + z ∈ A ∧
    x + y + z ∈ A ∧ [x, y, z, x + y, x + z, y + z, x + y + z].Nodup

/-- Prefix discrepancy from density two thirds, including the empty prefix. -/
noncomputable def excess (A : Finset ℕ) (t : ℕ) : ℝ :=
  ((A ∩ Finset.Icc 1 t).card : ℝ) - 2 * t / 3

/-- Largest prefix discrepancy through N. -/
noncomputable def record (A : Finset ℕ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' (by simp) (excess A)

open Finset
open scoped Pointwise

def link (A : Finset ℕ) (m : ℕ) : Finset ℕ :=
  (Ico 1 m).filter fun v => v ∈ A ∧ m - v ∈ A

structure Window (A : Finset ℕ) (K : ℝ) (T H : ℕ) (M : Finset ℕ) : Prop where
  big : 10^12 ≤ K
  top : 3 * K ≤ T
  lo : 10 * (H : ℝ) ≤ K
  hi : K ≤ 10.01 * H
  peak : excess A T = K
  near : ∀ m ∈ M, T < m + H ∧ m ≤ T
  many : 0.65 * (H : ℝ) < M.card
  odds : 0.15 * (H : ℝ) ≤ (M.filter Odd).card

structure Clean (A : Finset ℕ) (K : ℝ) (m : ℕ) : Prop where
  pos : 0 < m
  exists_set : ∃ S : Finset (ZMod m), Disjoint S (S + S) ∧
    (∀ v ∈ S, -v ∈ S) ∧ S.image ZMod.val ⊆ link A m ∧
    (m : ℝ) / 3 + K < S.card ∧ ((link A m).card : ℝ) - S.card < 0.003 * K

def arc (d u v : ℕ) : Prop := d < 3 * (u * v % d) ∧ 3 * (u * v % d) < 2 * d

instance (d u v : ℕ) : Decidable (arc d u v) := by unfold arc; infer_instance

def band (m d u : ℕ) := (Ico 1 m).filter (arc d u)

structure Model (A : Finset ℕ) (K : ℝ) (m d u : ℕ) : Prop where
  pos : 0 < m
  order : 2 ≤ d
  mod3 : d % 3 = 2
  dvd : d ∣ m
  unit : Nat.Coprime u d
  lt : u < d
  large : 3 * K < (↑(m / d) : ℝ)
  holes : (((band m d u) \ (link A m)).card : ℝ) < ((m / d : ℕ) : ℝ) / 3
  loss : (((link A m) \ (band m d u)).card : ℝ) < 0.003 * K

noncomputable def freq (d u : ℕ → ℕ) (m : ℕ) : ℝ := (u m : ℝ) / d m

end IntervalCubes
