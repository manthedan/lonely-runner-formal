module

public import RankThree.AlonDubiner
public import RankThree.Alternating
public import RankThree.ConcentrationUnits
public import RankThree.InsideLabels
public import RankThree.Range

/-! Parameters and reductions from the projected tuple. -/
@[expose] public section
namespace RankThree
open Finset Module
open scoped Classical

/-- Three times the packing constant permits packing only unit blocks. -/
def packLimit := 3 * adBound 3

/-- Short residues after normalization are bounded in units of p. -/
def weightLimit := 3 * (packLimit + (2 * packLimit + 200))

abbrev Space (p : ℕ) := ZMod p × ZMod p × ZMod p

variable {p q : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]

theorem coarse_upper (p q : ℕ) (hp : p.Prime) (hq : 1 ≤ q) :
    davenport (ZMod p × ZMod p × ZMod (p*q)) ≤ (q-1)*p + adBound 3*p := by
  have := Fact.mk hp
  exact davenport_le_AD hp hq fun a => alonDubiner (fun i => project (a i))

omit [DecidableEq ι] in
/-- Descent cannot reach the zero subspace. Otherwise every singleton
in the inside set is a projected zero sum. -/
theorem nonzero_space (hq : 200 ≤ q)
    (a : ι → ZMod p × ZMod p × ZMod (p*q))
    {U S : Finset ι} {W : Submodule (ZMod p) (Space p)} {R : Fin 3 → Finset ι}
    (hU : q*p ≤ U.card)
    (hfree : ∀ t ⊆ U, t.Nonempty → ∑ i ∈ t, a i ≠ 0)
    (h : Reserves (fun i => project (a i)) U W S R) : W ≠ ⊥ := by
  have hp := (Fact.out : p.Prime).two_le
  have : NeZero q := ⟨by omega⟩
  intro hz
  have hs : Fintype.card (ZMod q) ≤ S.card := by
    rw [ZMod.card]
    have h1 := Nat.mul_le_mul_left (q-90) hp
    rw [Nat.sub_mul, Nat.sub_mul] at h1
    have := h.exceptions
    omega
  obtain ⟨t, ht, hn, he⟩ := force_of_card (fun i => blockResidue a {i}) S hs
  apply hfree _ (ht.trans h.subset) hn
  have hi (i) (h' : i ∈ t) : a i = kernelInclusion p q (blockResidue a {i}) := by
    have hw := (h.inside i (h.subset (ht h'))).mp (ht h')
    rw [hz, Submodule.mem_bot] at hw
    simpa using (kernelInclusion_blockResidue (by omega : 0 < p) (by omega : 0 < q)
      (a := a) {i} (by simpa using hw)).symm
  rw [sum_congr rfl hi, ← map_sum, he, map_zero]

end RankThree
