module

public import UniformCount.FullClasses
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Fix the real capacities, but allow the site, the integer witness,
the kernel order and all the marks to vary with the modulus. Only finitely
many sites need open representations. -/

public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J] {m D : ℕ}

theorem uniform_slack (y : I → J → ℤ) (w : I → ℝ) (R : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : J → ℤ,
      (∃ t : I → ℝ, (∀ i, 0 < t i ∧ t i < w i) ∧
        ∀ j, ∑ i, t i * y i j = (x j : ℝ)) →
      ∃ t : I → ℝ, (∀ i, (R:ℝ) < n*t i ∧ n*t i + R ≤ n*w i) ∧
        ∀ j, ∑ i, t i * y i j = (x j:ℝ) := by
  classical
  let b (j) := ⌈∑ i, w i * |(y i j : ℝ)|⌉
  let E := Fintype.piFinset (fun j => Icc (-b j) (b j))
  let openSite (x : J → ℤ) := ∃ t : I → ℝ, (∀ i, 0 < t i ∧ t i < w i) ∧
    ∀ j, ∑ i, t i * y i j = (x j : ℝ)
  have bound (x) (hx : openSite x) : x ∈ E := by
    obtain ⟨t,ht,he⟩ := hx
    refine Fintype.mem_piFinset.mpr fun j => mem_Icc.mpr (abs_le.mp ?_)
    have h : |(x j : ℝ)| ≤ (b j : ℝ) := by
      rw [← he]
      apply (abs_sum_le_sum_abs ..).trans
      apply le_trans _ (Int.le_ceil _)
      exact sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_pos (ht i).1]
        exact mul_le_mul_of_nonneg_right (ht i).2.le (abs_nonneg _)
    exact_mod_cast h
  have pick (x) : ∃ t : I → ℝ, openSite x → (∀ i, 0 < t i ∧ t i < w i) ∧
      ∀ j, ∑ i, t i * y i j = (x j : ℝ) := by
    by_cases h : openSite x
    · obtain ⟨t,ht⟩ := h; exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun hx => (h hx).elim⟩
  choose s hs using pick
  let rate x i := min (s x i) (w i-s x i)
  let N x i := ⌈(R:ℝ) / rate x i⌉₊ + 1
  refine ⟨E.sup (fun x => univ.sup (N x)),?_⟩
  intro n hn x hx
  obtain ⟨ht,he⟩ := hs x hx
  refine ⟨s x,?_,he⟩
  · intro i
    have hl : N x i ≤ n := (le_sup (f := N x) (mem_univ i)).trans
      ((le_sup (f := fun x => univ.sup (N x)) (bound x hx)).trans hn)
    have hlt : (R:ℝ)/rate x i < n := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hl)
    have hp : 0 < rate x i := lt_min (ht i).1 (sub_pos.mpr (ht i).2)
    have h := (div_lt_iff₀ hp).mp hlt
    exact ⟨h.trans_le (mul_le_mul_of_nonneg_left (min_le_left ..) (Nat.cast_nonneg _)),
      by linarith [h.trans_le (mul_le_mul_of_nonneg_left
        (show rate x i ≤ w i-s x i from min_le_right ..) (Nat.cast_nonneg n))]⟩

theorem fixed_sites [Nonempty I] (y : I → J → ℤ) (w : I → ℝ) (hm : 1 ≤ m) (hD : 0 < D) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P G V W : Type) [DecidableEq P] [AddCommGroup G] [AddCommGroup V]
      [AddCommGroup W] (q : ℕ) (a : P → G) (ι : ZMod q →+ G) (π : G →+ V),
      π.ker = ι.range → (∀ v : V, n • v = 0) →
      ∀ A : Finset (ZMod q), A.card < m →
      (∀ T : Finset P, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A) →
      ∀ C : I → Finset P, Pairwise (Function.onFun Disjoint C) →
      (∀ i, (n:ℝ)*w i ≤ (C i).card) →
      ∀ g : I → G, (∀ i, ∀ p ∈ C i, π (a p) = π (g i)) →
      (∀ i, Ready m a (C i) (g i)) →
      ∀ (F : V →+ W) (l : (J → ℤ) →+ W), (∀ v ∈ F.ker, D • v = 0) →
      (∀ i, F (π (g i)) = l (y i)) →
      ∀ (z : I → ℤ) (t : I → ℝ), (∀ i, 0 < t i ∧ t i < w i) →
      (∀ j, ∑ i, t i * y i j = (eval y z j : ℝ)) →
      ∃ c ∈ A, ι c = n • eval g z := by
  obtain ⟨R,hR⟩ := class_site y hm hD
  obtain ⟨N,hN⟩ := uniform_slack y w R
  refine ⟨N,?_⟩
  intro n hn P G V W _ _ _ _ q a ι π he hv A hA ha C hd hw g hg hr F l hF hl z t ht ht'
  obtain ⟨u,hu,hu'⟩ := hN n hn _ ⟨t,ht,ht'⟩
  exact hR P G V W q n a ι π he hv A hA ha C hd g hg hr F l hF hl z u hu'
    fun i => ⟨(hu i).1,(hu i).2.trans (hw i)⟩

end UniformCount.Columns
