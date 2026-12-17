module

public import CoprimeThirds.Endpoint
public import CoprimeThirds.Fifteen
public import CoprimeThirds.Even
public import CoprimeThirds.Multiples
public import CoprimeThirds.DirectedRemoval

/-!
# Unrestricted sharp and sparse upper bounds

At order three the descent starts and ends at the same modulus, so
even parameter five gives a sharp bound after rounding. Uniform removal
transfers the finite bound to sets with few primitive sums.
-/

@[expose] public section
namespace CoprimeThirds.Rank
open Finset

theorem all_upper {n : ℕ} [NeZero n] (ho : Odd n) (hd : 3 ∣ n)
    {A : Finset (ZMod n)} (hf : Free A) : #A ≤ bound n := by
  rcases (Nat.le_of_dvd (NeZero.pos n) hd).eq_or_lt with he | hn
  · subst n
    have h := radical_bound hd (by decide : 2 ≤ 5) (by
      intro t ht h
      have : t = 1 := Nat.eq_one_of_dvd_one h
      omega) (by simp [Nat.prime_three.primeFactors]) hf
    rw [show bound 3 = 1 by decide]
    omega
  apply odd_bound ho hd hn _ hf
  intro p hp h7
  have hpr := Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
  exact endpoint h7 (hpr.odd_of_ne_two (by omega))

theorem upper_all {n : ℕ} [NeZero n] (hn : 2 ∣ n ∨ 3 ∣ n)
    {A : Finset (ZMod n)} (hf : Free A) : #A ≤ bound n := by
  by_cases h₂ : 2 ∣ n
  · exact even_upper h₂ hf
  exact all_upper (by rw [Nat.odd_iff]; omega) (hn.resolve_left h₂) hf

theorem maximum (n : ℕ) [NeZero n] (hn : 2 ∣ n ∨ 3 ∣ n) :
    IsGreatest {k : ℕ | ∃ A : Finset (ZMod n), Free A ∧ A.card = k} (bound n) := by
  obtain ⟨A,_,hf,he⟩ := multiples_lower n hn
  refine ⟨⟨A,hf,he⟩,?_⟩
  rintro _ ⟨B,hB,rfl⟩
  exact upper_all hn hB

theorem sparse_upper_all (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) [NeZero n], 2 ∣ n ∨ 3 ∣ n → ∀ A : Finset (ZMod n),
      ((triples A).card : ℝ) ≤ δ * n^2 → (#A : ℝ) ≤ bound n + ε * n := by
  obtain ⟨_,δ,hδ,hr⟩ := directed_removal ε hε
  refine ⟨δ,hδ,?_⟩
  intro n inst hn A ha
  obtain ⟨S,hs,ht,he⟩ := hr n A ha
  have hc : (#(A \ S) : ℝ) + #S = #A := by exact_mod_cast card_sdiff_add_card_eq_card hs
  have hu : (#S : ℝ) ≤ bound n := Nat.cast_le.mpr (upper_all hn ht.free)
  linarith only [hc,hu,he]

theorem sparse_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) [NeZero n], Odd n → 3 ∣ n → ∀ A : Finset (ZMod n),
      ((triples A).card : ℝ) ≤ δ * n^2 → (#A : ℝ) ≤ bound n + ε * n := by
  obtain ⟨δ,hδ,hu⟩ := sparse_upper_all ε hε
  exact ⟨δ,hδ,fun n _ _ hd => hu n (.inr hd)⟩

end CoprimeThirds.Rank
