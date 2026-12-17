module

public import RankThree.RationalBoolean
public import RankThree.AllCancel
public import Mathlib.Algebra.Field.ZMod

/-! Cancellation for rational labels with integral zero-set sums.
There is no bound on the number of positions or the heights of the labels.
Positions projecting to zero are allowed. -/

public section
namespace RankThree
open Finset

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]

theorem rational_cancel (S : Finset ι) (y : ι → ZMod p × ZMod p)
    (x : ι → ℚ) (c : ι → ℤ) (f : Finset ι → ℤ)
    (hx : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → (∑ i ∈ I, x i) = (f I : ℚ))
    (hc : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → (p : ℤ) ∣ f I - ∑ i ∈ I, c i)
    (d : ℕ) (F : ℤ → ZMod p) (hF : DiffDegree d F) (hd : d+2*(p-1) < S.card) :
    ∑ I ∈ S.powerset, (if ∑ i ∈ I, y i = 0 then
      (-1 : ZMod p)^I.card * F (f I) else 0) = 0 := by
  obtain ⟨C, _, hC⟩ := all_cancel
  let M := ∑ I ∈ S.powerset, |f I|
  have hm : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  have hI (I : Finset ι) (hi : I ⊆ S) : |f I| ≤ M :=
    single_le_sum (f := fun I => |f I|) (fun _ _ => abs_nonneg _) (mem_powerset.mpr hi)
  obtain ⟨q,hq,a,ha⟩ := rational_crt S (fun I => ∑ i ∈ I, y i = 0) x c f hx hc
    ((C : ℤ)*M).natAbs
  have he : (C:ℤ)*M < ((p*q : ℕ):ℤ) := by
    have := Nat.le_mul_of_pos_left q (Fact.out : p.Prime).pos
    omega
  exact hC (by omega : 1 ≤ q) S y M hm he a f
    (fun I hi hz => ⟨hI I hi, ha I hi hz⟩) d F hF hd

/-- The Boolean polynomial with coefficients b evaluates on I as
the sum of b(U) over all subsets U of I. -/
theorem rational_boolean_cancel (S : Finset ι) (y : ι → ZMod p × ZMod p)
    (x : ι → ℚ) (c : ι → ℤ) (f : Finset ι → ℤ)
    (hx : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → (∑ i ∈ I, x i) = (f I : ℚ))
    (hc : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → (p : ℤ) ∣ f I - ∑ i ∈ I, c i)
    (j k : ℕ) (b : Finset ι → ZMod p) (hb : ∀ U ⊆ S, k < U.card → b U = 0)
    (hd : j + k + 2*(p-1) < S.card) :
    ∑ I ∈ S.powerset, (if ∑ i ∈ I, y i = 0 then (-1 : ZMod p)^I.card *
      ((Ring.choose (f I) j : ℤ) : ZMod p) * (∑ U ∈ I.powerset, b U) else 0) = 0 := by
  let a := fun I : Finset ι => if ∑ i ∈ I, y i = 0 then (-1 : ZMod p)^I.card *
      ((Ring.choose (f I) j : ℤ) : ZMod p) else 0
  have h (T : Finset ι) (ht : T ⊆ S) (hT : j+2*(p-1) < T.card) : ∑ I ∈ T.powerset, a I = 0 :=
    rational_cancel T y x c f (fun I hi => hx I (hi.trans ht))
      (fun I hi => hc I (hi.trans ht)) j _ (DiffDegree.int_choose j) hT
  simpa only [a, ite_mul, zero_mul] using weighted_boolean_sum S a b _ _ h hb (by omega)

/-- If every nonempty zero set has positive weight, some zero set (possibly
empty in the vacuous range) has weight at least the length minus 2(p−1). -/
theorem rational_max (S : Finset ι) (y : ι → ZMod p × ZMod p)
    (x : ι → ℚ) (c : ι → ℤ) (f : Finset ι → ℤ)
    (hx : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → (∑ i ∈ I, x i) = (f I : ℚ))
    (hc : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → (p : ℤ) ∣ f I - ∑ i ∈ I, c i)
    (hp : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → I.Nonempty → 0 < f I) :
    ∃ I ⊆ S, ∑ i ∈ I, y i = 0 ∧ ((S.card - 2*(p-1) : ℕ) : ℤ) ≤ f I := by
  have h0 : f ∅ = 0 := by
    have h := hx ∅ (empty_subset _) (by simp)
    simpa using h.symm
  by_cases hsmall : S.card ≤ 2*(p-1)
  · exact ⟨∅, empty_subset _, by simp, by rw [h0]; omega⟩
  by_contra! hn
  let m := S.card - 2*(p-1) - 1
  have hh := rational_cancel S y x c f hx hc m _
    ((DiffDegree.int_choose m).shift (-1)) (by unfold m; omega)
  rw [sum_eq_single ∅] at hh
  · simp [h0, choose_neg_one] at hh
  · intro I hi hne
    have hi' := mem_powerset.mp hi
    split
    next hz =>
      have := hn I hi' hz
      have := hp I hi' hz (ne_empty_iff_nonempty.mp hne)
      rw [choose_shift_zero m (f I) (by omega) (by unfold m; omega), Int.cast_zero, mul_zero]
    next => rfl
  · simp

/-- A formulation directly in terms of rational sums, without choosing
an integer weight function off the zero sets. -/
theorem rational_max_intrinsic (S : Finset ι) (y : ι → ZMod p × ZMod p)
    (x : ι → ℚ) (c : ι → ℤ)
    (hx : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → ∃ z : ℤ,
      (∑ i ∈ I, x i) = z ∧ (p : ℤ) ∣ z - ∑ i ∈ I, c i)
    (hp : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → I.Nonempty → 0 < ∑ i ∈ I, x i) :
    ∃ I ⊆ S, ∑ i ∈ I, y i = 0 ∧ ((S.card - 2*(p-1) : ℕ) : ℚ) ≤ ∑ i ∈ I, x i := by
  classical
  have h (I : Finset ι) : ∃ z : ℤ, I ⊆ S → ∑ i ∈ I, y i = 0 →
      (∑ i ∈ I, x i) = z ∧ (p : ℤ) ∣ z - ∑ i ∈ I, c i := by
    by_cases hi : I ⊆ S ∧ ∑ i ∈ I, y i = 0
    · obtain ⟨z,hz⟩ := hx I hi.1 hi.2
      exact ⟨z, fun _ _ => hz⟩
    exact ⟨0, fun h₁ h₂ => (hi ⟨h₁,h₂⟩).elim⟩
  choose f hf using h
  obtain ⟨I,hi,hz,he⟩ := rational_max S y x c f (fun I hi hz => (hf I hi hz).1)
    (fun I hi hz => (hf I hi hz).2) (by
      intro I hi hz hn
      have hpos := hp I hi hz hn
      rw [(hf I hi hz).1] at hpos
      exact_mod_cast hpos)
  refine ⟨I,hi,hz,?_⟩
  rw [(hf I hi hz).1]
  exact_mod_cast he

end RankThree
