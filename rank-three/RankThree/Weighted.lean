module

public import RankThree.RationalBoolean
public import RankThree.AllCancel

/-! The weighted proposition in Boolean monomial coordinates. A coefficient
function b supported on sets of size at most k represents a multilinear
polynomial of degree at most k. Evaluation on I sums b over subsets of I. -/
public section
namespace RankThree
open Finset Module
open scoped Classical

variable {p q : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]

/-- One-dimensional cancellation for all lengths. -/
theorem weighted_line (hq : 1 ≤ q) (S : Finset ι) (y : ι → ZMod p)
    (hy : ∀ i ∈ S, y i ≠ 0) (M : ℤ) (hm : 0 ≤ M) (he : 200*M < ((p*q : ℕ):ℤ))
    (c : ι → ZMod (p*q)) (f : Finset ι → ℤ)
    (hf : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → |f I| ≤ M ∧ (f I : ZMod (p*q)) = ∑ i ∈ I, c i)
    (j k : ℕ) (b : Finset ι → ZMod p) (hb : ∀ U ⊆ S, k < U.card → b U = 0)
    (hd : j + k + (p-1) < S.card) :
    ∑ I ∈ S.powerset, (if ∑ i ∈ I, y i = 0 then (-1 : ZMod p)^I.card *
      ((Ring.choose (f I) j : ℤ) : ZMod p) * (∑ U ∈ I.powerset, b U) else 0) = 0 := by
  let a := fun I : Finset ι => if ∑ i ∈ I, y i = 0 then (-1 : ZMod p)^I.card *
      ((Ring.choose (f I) j : ℤ) : ZMod p) else 0
  let l := LinearMap.fst (ZMod p) (ZMod p) (ZMod p × ZMod p)
  let W := l.ker
  let z : ι → Space p := fun i => (y i, 0)
  have hw : finrank (ZMod p) W = 2 := by
    have hr : LinearMap.range l = ⊤ := LinearMap.range_eq_top.mpr fun y => ⟨(y,0),rfl⟩
    have := l.finrank_range_add_finrank_ker
    rw [hr, finrank_top] at this
    simp only [finrank_prod, finrank_self] at this
    unfold W
    omega
  have hz (I : Finset ι) : ∑ i ∈ I, z i ∈ W ↔ ∑ i ∈ I, y i = 0 := by
    rw [LinearMap.mem_ker, map_sum]
    rfl
  have h (T : Finset ι) (ht : T ⊆ S) (hT : j+(p-1) < T.card) : ∑ I ∈ T.powerset, a I = 0 := by
    have hc (I : Finset ι) (hi : I ⊆ T) (hI : ∑ i ∈ I, z i ∈ W) :=
      hf I (hi.trans ht) ((hz I).mp hI)
    have hF := (DiffDegree.int_choose (R := ZMod p) j).comp (AddMonoidHom.snd (Space p) ℤ)
    have hdim : finrank (ZMod p) (Space p) = 3 := by simp [Space, finrank_prod]
    have hlen : j+(3-finrank (ZMod p) W)*(p-1) < T.card := by rw [hw]; simpa
    by_cases hpd : p ≤ j
    · have hh := line_cancel W hdim hw hm he T z (fun i hi => hy i (ht hi)) f c hc j hpd _ hF hlen
      simp only [hz] at hh
      exact hh
    · have hh := short_cancel W hdim hq T z f c (fun I hi hI => (hc I hi hI).2) j _ hF hlen
        (by omega)
      simp only [hz] at hh
      exact hh
  simpa only [a, ite_mul, zero_mul] using weighted_boolean_sum S a b _ _ h hb (by omega)

/-- Plane cancellation for all lengths, including positions labelled zero. -/
theorem weighted_plane : ∃ C : ℕ, 1 ≤ C ∧ ∀ {p q : ℕ} [Fact p.Prime] (_hq : 1 ≤ q)
    {ι : Type} [DecidableEq ι] (S : Finset ι) (y : ι → ZMod p × ZMod p)
    (M : ℤ) (_hm : 0 ≤ M) (_he : (C:ℤ)*M < ((p*q : ℕ):ℤ))
    (c : ι → ZMod (p*q)) (f : Finset ι → ℤ),
    (∀ I ⊆ S, ∑ i ∈ I, y i = 0 → |f I| ≤ M ∧ (f I : ZMod (p*q)) = ∑ i ∈ I, c i) →
    ∀ (j k : ℕ) (b : Finset ι → ZMod p), (∀ U ⊆ S, k < U.card → b U = 0) →
    j + k + 2*(p-1) < S.card →
    ∑ I ∈ S.powerset, (if ∑ i ∈ I, y i = 0 then (-1 : ZMod p)^I.card *
      ((Ring.choose (f I) j : ℤ) : ZMod p) * (∑ U ∈ I.powerset, b U) else 0) = 0 := by
  obtain ⟨C,hC,h⟩ := all_cancel
  refine ⟨C,hC,?_⟩
  intro p q hp hq ι _ S y M hm he c f hf j k b hb hd
  let a := fun I : Finset ι => if ∑ i ∈ I, y i = 0 then (-1 : ZMod p)^I.card *
      ((Ring.choose (f I) j : ℤ) : ZMod p) else 0
  have ha (T : Finset ι) (ht : T ⊆ S) (hT : j+2*(p-1) < T.card) : ∑ I ∈ T.powerset, a I = 0 :=
    h hq T y M hm he c f (fun I hi => hf I (hi.trans ht)) j _ (DiffDegree.int_choose j) hT
  simpa only [a, ite_mul, zero_mul] using weighted_boolean_sum S a b _ _ ha hb (by omega)

end RankThree
