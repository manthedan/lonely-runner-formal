module

public import UniformCount.PlaneUniform
public import UniformCount.PlaneProjection
import UniformCount.Composite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The dimension-two split, at every sufficiently large prime power.
Only the two-row height bound and the loss denominator enter the
threshold, in addition to the number of marks. -/

public section
namespace UniformCount
open Finset

theorem third_split (m L B : ℕ) (hm : 1 ≤ m) (hL : 4 ≤ L) :
    ∃ M N : ℕ, ∀ (p k : ℕ), p.Prime → N ≤ p^k →
      let n := p^k
      ∀ (q : ℕ) (G : Type) [AddCommGroup G] [Finite G]
        (ι : ZMod q →+ G) (π : G →+ ZMod n × ZMod n × ZMod n), π.ker = ι.range →
      ∀ (r : ℕ) (a : Fin r → G), (m+2)*n ≤ r →
      (∀ T : Finset (Fin r), T.Nonempty → ∑ i ∈ T, π (a i) = 0 → n < T.card) →
      ∀ A : Finset (ZMod q), A.card < m → 0 ∉ A →
      (∀ T : Finset (Fin r), T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A) →
      ∀ S : Finset (Fin r), L*(r-S.card) ≤ n →
      ∀ F : ZMod n × ZMod n × ZMod n →+ ZMod n × ZMod n, Nat.card F.ker ≤ B*n →
      (∀ i ∈ S, ∃ x y : ℤ, F (π (a i)) = ((x : ZMod n), (y : ZMod n)) ∧
        x.natAbs ≤ B ∧ y.natAbs ≤ B) →
      ∃ U ⊆ S, L*(r-U.card) ≤ 2*n ∧
        ((∃ l : ZMod n × ZMod n × ZMod n →+ ZMod n, Nat.card (F.prod l).ker ≤ M ∧
          ∀ i ∈ U, ∃ z : ℤ, l (π (a i)) = z ∧ z.natAbs ≤ M) ∨
          PlanarData L B a ι π A U F) := by
  let X := 2*adBound 3
  obtain ⟨D,hD⟩ := subgroup_scale (1/4) (by norm_num)
  have hpos : 0 < D := by
    by_contra! h
    rw [show D = 0 by omega] at hD
    norm_num at hD
  obtain ⟨M,N,h⟩ := Columns.uniform_split m L B (D^3) X hm (by omega) (Nat.pow_pos hpos)
  refine ⟨M,N,?_⟩
  intro p k hp hn n q G _ _ ι π he r a hr hfree A hA h0 ha S hs F hf hv
  have hn' : 0 < n := pow_pos hp.pos _
  let : NeZero n := ⟨hn'.ne'⟩
  have hx : r ≤ X*n := by
    by_contra! h
    obtain ⟨t,_,ht,hz⟩ := composite_zero hn' (π ∘ a) univ (by simpa using h.le)
    exact (hfree t (card_pos.mp (by omega)) hz).ne ht.symm
  have hs' := (Nat.mul_le_mul_right _ hL).trans hs
  rw [Nat.add_mul] at hr
  have dense (U : Finset (Fin r)) (hl : L*(S.card-U.card) ≤ n) :
      n^3 < D^3 * Nat.card (AddSubgroup.closure (↑(U.image (π ∘ a)) : Set (Row.Cube n))) := by
    have np : ¬ Packs (π ∘ a) U m := fun pack =>
      hA.not_ge (pack.marks he A h0 (fun t _ h => ha t h))
    apply (subgroup_density hp (show n = p^k from rfl) (by norm_num : (0:ℝ) < 1/4) hD
      _ (π ∘ a) U (fun _ h => AddSubgroup.subset_closure (mem_image_of_mem _ h)) hm np).2
    have hlen : 4*(m:ℝ)*n + 5*n < 4*(U.card:ℝ) := by
      have := (Nat.mul_le_mul_right _ hL).trans hl
      exact_mod_cast (show 4*m*n+5*n < 4*U.card by rw [Nat.mul_assoc]; omega)
    linarith
  obtain ⟨U,hu,hl,hout⟩ := h n hn _ G q a ι π he A hA ha F hf S (by omega)
    ((show S.card ≤ r by simpa using S.card_le_univ).trans hx) (by
      intro i hi
      obtain ⟨x,y,he,hx,hy⟩ := hv i hi
      refine ⟨(fun j => if j = 0 then x else y),he,fun j => ?_⟩
      fin_cases j
      · exact hx
      exact hy) (fun U _ => dense U)
  refine ⟨U,hu,?_,hout⟩
  apply (Nat.mul_le_mul_left L (show r-U.card ≤ r-S.card+(S.card-U.card) by omega)).trans
  rw [Nat.mul_add]; omega

end UniformCount
