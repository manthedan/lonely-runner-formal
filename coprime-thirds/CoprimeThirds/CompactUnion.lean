module

public import CoprimeThirds.CompactTransfer
public import CoprimeThirds.UnionProfile

/-!
# Uniform stability for the union examples

For fixed q the admissibility and rigidity statements use only 3q
coordinates, independent of the order. Compactness therefore gives
a uniform gap, and a minimum of finitely many gaps suffices for the
bounded-prime assertion.
-/

@[expose] public section
namespace CoprimeThirds
open Finset

namespace Rank

lemma outside_zero {q : ℕ} [NeZero q] (hq : q.Prime) (h5 : 5 ≤ q)
    (f : ZMod (3*q) → ℝ) (hu : UnitRow f) (hv : Constraints (q+1) f)
    (he : (q:ℝ)+2 ≤ ∑ i, f i) : ∀ i ∈ outside q, f i = 0 := by
  intro i hi
  obtain ⟨h3,hq'⟩ := (mem_filter.mp hi).2
  exact union_profile hq h5 f hu hv he i h3 hq'

lemma uniform_gap (ε : ℝ) (he : 0 < ε) (K : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (q : ℕ) [NeZero q], q ≤ K → q.Prime → 5 ≤ q →
      ∀ f : ZMod (3*q) → ℝ, UnitRow f → Constraints (q+1) f →
        (q:ℝ)+2 ≤ (∑ i, f i) + ρ * (↑(3*q : ℕ) : ℝ) → (∑ i ∈ outside q, f i) ≤ ε := by
  have fixed (q : ℕ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ [NeZero q], q.Prime → 5 ≤ q →
      ∀ f : ZMod (3*q) → ℝ, UnitRow f → Constraints (q+1) f →
        (q:ℝ)+2 ≤ (∑ i, f i) + ρ * (↑(3*q : ℕ) : ℝ) → (∑ i ∈ outside q, f i) ≤ ε := by
    by_cases h : q.Prime ∧ 5 ≤ q
    · let : NeZero q := ⟨h.1.ne_zero⟩
      obtain ⟨ρ,hρ,hgap⟩ := mass_gap _ _ _ (outside_zero h.1 h.2) ε he
      exact ⟨ρ,hρ,fun _ _ => hgap⟩
    exact ⟨1,one_pos,fun hq h5 => False.elim (h ⟨hq,h5⟩)⟩
  choose d hd hgap using fixed
  obtain ⟨k,_,hmin⟩ := (range (K+1)).exists_min_image d ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨d k,hd k,?_⟩
  intro q inst hk hq h5 f hu hv hx
  exact hgap q hq h5 f hu hv (hx.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (hmin q (mem_range.mpr (by omega))) (by positivity)) _))

end Rank

open Rank

/-- Every exact maximizer in a union row equals its listed union. -/
theorem union_equality {n : ℕ} [NeZero n] (hn : 3 < n) (ho : Odd n) (hd : 3 ∣ n)
    (hc : 15 ∣ n ∨ ¬ 9 ∣ n) {A : Finset (ZMod n)} (hf : Free A)
    (he : #A = bound n) : Listed A := by
  obtain ⟨q,hq,h5,hqn,hm,_,hb,hl,_⟩ := union_parameter ho hd hn hc
  let : NeZero q := ⟨hq.ne_zero⟩
  have hdq := ((Nat.coprime_primes Nat.prime_three hq).mpr
    (by omega)).mul_dvd_of_dvd_of_dvd hd hqn
  have hv := union_valid hd hc hq h5 hdq hm hf
  have hsum : (q:ℝ)+2 ≤ ∑ i, density A hdq i := by
    simpa only [zero_mul,add_zero] using near_total (A := A) (δ := 0) hdq hb
      (by rw [he,zero_mul,add_zero])
  have hout := sum_eq_zero (outside_zero hq h5 _ (density_unit A hdq) hv hsum)
  rw [outside_mass] at hout
  have hz := (div_eq_zero_iff.mp hout).resolve_right (divisor_pos hdq).ne'
  have hs : A ⊆ multiples n 3 ∪ multiples n q :=
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.cast_eq_zero.mp hz))
  rwa [eq_of_subset_of_card_le hs ((listed_odd ho hd hl).2.trans he.symm).le]

/-- Uniform gap for free sets in every union row with bounded q. -/
theorem union_outliers (ε : ℝ) (he : 0 < ε) (K : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (n : ℕ) [NeZero n], 3 < n → Odd n → 3 ∣ n →
      (15 ∣ n ∨ ¬ 9 ∣ n) → relevant n K → ∀ S : Finset (ZMod n), Free S →
      (bound n : ℝ) ≤ #S + ρ * n → ∃ T : Finset (ZMod n), Listed T ∧
        (#(S \ T) : ℝ) ≤ ε * n := by
  obtain ⟨ρ,hρ,hgap⟩ := uniform_gap ε he (5+K)
  refine ⟨ρ,hρ,?_⟩
  intro n inst hn ho hd hc hr S hf ha
  obtain ⟨q,hq,h5,hqn,hm,_,hb,hl,hk⟩ := union_parameter ho hd hn hc
  let : NeZero q := ⟨hq.ne_zero⟩
  have hdq := ((Nat.coprime_primes Nat.prime_three hq).mpr
    (by omega)).mul_dvd_of_dvd_of_dvd hd hqn
  have hv := union_valid hd hc hq h5 hdq hm hf
  have hout := hgap q (hk _ hr) hq h5 _ (density_unit S hdq) hv (near_total hdq hb ha)
  rw [outside_mass,div_le_iff₀ (divisor_pos hdq)] at hout
  exact ⟨_,hl,hout.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self ..)) he.le)⟩

theorem sparse_union (ε : ℝ) (he : 0 < ε) (K : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) [NeZero n], 3 < n → Odd n → 3 ∣ n →
      (15 ∣ n ∨ ¬ 9 ∣ n) → ∀ A : Finset (ZMod n),
      ((triples A).card : ℝ) ≤ δ * n^2 → Stable K ε δ A :=
  sparse_from_outliers (fun n => 15 ∣ n ∨ ¬ 9 ∣ n) ε he K (union_outliers (ε/5) (by positivity) K)

end CoprimeThirds
