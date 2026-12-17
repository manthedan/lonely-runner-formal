module

public import RankThree.DensePair
public import RankThree.Cocycle

/-! A common completion in the quotient plane. -/
@[expose] public section
namespace RankThree
open Finset Module
open scoped Classical

structure Balanced (p : ℕ) [Fact p.Prime] {G ι : Type} [AddCommGroup G] [Fintype G]
    [Module (ZMod p) G] (S : Finset ι) (y : ι → G) : Prop where
  dim : finrank (ZMod p) G = 2
  nz : ∀ i ∈ S, y i ≠ 0
  size : 3*p-1 ≤ S.card
  line : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
    (S.filter fun i => y i ∈ V).card ≤ 2*p-2 ∧ 2*p-1 ≤ (S.filter fun i => y i ∉ V).card

variable {G ι : Type} [AddCommGroup G] [Fintype G] [DecidableEq ι] {p : ℕ}
  [Fact p.Prime] [Module (ZMod p) G] {S : Finset ι} {y : ι → G}

theorem Balanced.complete (h : Balanced p S y) (R : Finset ι) (hr : R.card ≤ p) :
    ∀ g : G, ∃ U ⊆ S \ R, ∑ i ∈ U, y i = g :=
  plane_cover_after h.dim S y h.nz h.size (fun V hv => (h.line V hv).2) R hr

end RankThree
