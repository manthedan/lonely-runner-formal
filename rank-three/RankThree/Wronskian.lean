module

public import RankThree.WronskianMultiplicity

/-! Missing coefficients force heavy slopes. In the second application a
slope can account for at most one full multiple of p, so at least two
different slopes are forced. -/

public section
namespace RankThree
open Wronskian Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]

omit [Fact p.Prime] in
private theorem small_multiplicity {m r : ℕ} (hc : r ≡ m [MOD p])
    (hp : 0 < r → 0 < m) (hr : r ≤ p) : r ≤ m := by
  change r % p = m % p at hc
  rcases hr.eq_or_lt with h | h
  · by_contra! hn
    have := hp (by omega)
    rw [h, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hc
    omega
  · rw [Nat.mod_eq_of_lt h] at hc
    exact hc.le.trans (Nat.mod_le _ _)

omit [Fact p.Prime] in
private theorem bounded_multiplicity {m r : ℕ} (hc : r ≡ m [MOD p])
    (hr : r < 2*p) : r ≤ m + p := by
  by_cases hs : r ≤ p
  · omega
  change r % p = m % p at hc
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hc
  have := Nat.mod_le m p
  omega

omit [DecidableEq ι] in
private theorem exists_heavy (s : Finset ι) (c : ι → ZMod p) (m : ZMod p → ℕ)
    (h : ∀ a, let r := (s.filter fun i => c i = a).card
              r ≡ m a [MOD p] ∧ (0 < r → 0 < m a))
    (hs : (∑ a, m a) < s.card) : ∃ x, p+1 ≤ (s.filter fun i => c i = x).card := by
  by_contra! hsmall
  apply hs.not_ge
  calc
    _ = ∑ a, (s.filter fun i => c i = a).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ _ := sum_le_sum fun a _ => small_multiplicity (h a).1 (h a).2 (Nat.le_of_lt_succ (hsmall a))

/-- Plane coverage obstruction, applied after discarding vertical factors. -/
theorem wronskian_one (s : Finset ι) (c : ι → ZMod p)
    (h₁ : p ≤ s.card) (_h₂ : s.card < 2*p)
    (h : ∀ i ∈ s, (∏ j ∈ s.erase i, (X - C (c j))).coeff (p-1) = 0) :
    ∃ x, p+1 ≤ (s.filter fun i => c i = x).card := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨m, hm, hr⟩ := multiplicity_budget s c hp (ZMod.natCast_self p) h₁ h
  exact exists_heavy s c m hr (by omega)

/-- The two-digit obstruction, with the same splitting argument at degree 2p. -/
theorem wronskian_two (s : Finset ι) (c : ι → ZMod p)
    (h₁ : 2*p ≤ s.card) (_h₂ : s.card < 3*p)
    (h : ∀ i ∈ s, (∏ j ∈ s.erase i, (X - C (c j))).coeff (2*p-1) = 0)
    (hmax : ∀ x, (s.filter fun i => c i = x).card ≤ 2*p-2) :
    ∃ x y, x ≠ y ∧ p+1 ≤ (s.filter fun i => c i = x).card ∧
      p+1 ≤ (s.filter fun i => c i = y).card := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨m, hm, hr⟩ := multiplicity_budget s c (by omega) (by simp) h₁ h
  obtain ⟨x, hx⟩ := exists_heavy s c m hr (by omega)
  by_contra hn
  have hs : s.card ≤ ∑ a, (m a + if a = x then p else 0) := by
    calc
      _ = ∑ a, (s.filter fun i => c i = a).card :=
        card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
      _ ≤ _ := by
        apply sum_le_sum
        intro a _
        by_cases he : a = x
        · rw [ite_eq_left he]
          exact bounded_multiplicity (hr a).1 (by have := hmax a; omega)
        · rw [ite_eq_right he, Nat.add_zero]
          apply small_multiplicity (hr a).1 (hr a).2
          by_contra! hy
          exact hn ⟨x, a, Ne.symm he, hx, hy⟩
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ x)] at hs
  omega

end RankThree
