module

public import RankThree.AnchorPair
public import RankThree.PhaseCells
public import RankThree.Unroll
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Simultaneous lifting in the balanced plane. An anchor and its
difference counts replace a progression and a lattice basis. The number
of cells and hence the multiplier do not depend on the prime. -/

public section
namespace RankThree
open Finset

theorem uniform_phase : ∃ D : ℕ, D = phaseBound (10^30) ∧ 1 ≤ D ∧
    ∀ {G ι : Type} [AddCommGroup G] [Fintype G] [DecidableEq ι]
      {p e : ℕ} [Fact p.Prime] [Module (ZMod p) G] [NeZero e]
      {S : Finset ι} {y : ι → G} {M : ℤ}, Balanced p S y → p ∣ e →
    (D:ℤ)*(4*M) ≤ e → ∀ (c : ι → ZMod e) (f : Finset ι → ℤ),
    (∀ I ⊆ S, ∑ i ∈ I, y i = 0 → |f I| ≤ M ∧ (f I : ZMod e) = ∑ i ∈ I, c i) →
    ∃ R ⊆ S, R.card ≤ p ∧ ∃ n : ℕ, 1 ≤ n ∧ n ≤ D ∧ ∃ χ : G →+ ZMod e,
      ∀ I ⊆ S \ R, 8*I.card ≤ p+6 →
        ∃ z : ℤ, 100000*|z| ≤ 3*(e : ℤ) ∧
          (z : ZMod e) = ∑ i ∈ I, (n • c i + χ (y i)) := by
  classical
  obtain ⟨D,ed,hD,hphase⟩ := phase_cells (10^30) (by decide)
  refine ⟨D,ed,hD,?_⟩
  intro G ι _ _ _ p e _ _ _ S y M h hpe he c f hf
  obtain ⟨R,hr,hc,E,B,hE,hB⟩ := h.anchor c f hf
  let A := {I : Finset ι // I ⊆ S \ R ∧ 8*I.card ≤ p+6}
  have : Nonempty A := ⟨⟨∅,empty_subset _,by simp⟩⟩
  let u (I : A) := ∑ i ∈ I.val, y i
  let v (I : A) := ∑ i ∈ I.val, c i
  have hex (x : G) : e • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), (ZMod.natCast_eq_zero_iff _ _).mpr hpe, zero_smul]
  have hh (I J : A) (a) (ha : a ∈ E) (b) (hb : b ∈ E) (d) (hd : d ∈ E)
      (g) (hg : g ∈ E) (hz : a-b+u I=d-g+u J) :
      ∃ z : ℤ, (D:ℤ)*|z| ≤ e ∧
        (z : ZMod e) = (B a - B b + v I) - (B d - B g + v J) := by
    obtain ⟨z,hz,ez⟩ := hB _ I.property.1 I.property.2 _ J.property.1 J.property.2
      a ha b hb d hd g hg hz
    exact ⟨z,(mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg D)).trans he,ez⟩
  obtain ⟨n,hn,hn',χ,hχ⟩ := hphase hex E hE B u v hh
  refine ⟨R,hr,hc,n,hn,hn',χ,?_⟩
  intro I hi hl
  obtain ⟨z,hz,ez⟩ := hχ ⟨I,hi,hl⟩
  refine ⟨z,hz,?_⟩
  rw [sum_add_distrib, ← map_sum, sum_nsmul]
  exact ez

end RankThree
