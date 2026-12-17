module

public import CoprimeThirds.SieveError

/-! # Uniform lower bound for witnesses in a prescribed progression

We impose one additional prime test from the quotient (n-x)/g.
A tested prime dividing the progression modulus causes no loss when
the prescribed class is already free of that prime. -/

@[expose] public section
namespace CoprimeThirds
open Finset Sieve

theorem progression_lower {n x L N a : ℕ} [NeZero n] (hL : 0 < L) (hx0 : 0 < x)
    (hx : 2*x < n)
    (ha : ∀ p : ℕ, p.Prime → p ∣ L → p ∣ a →
      ¬ p ∣ n.gcd x ∧ ¬ p ∣ ((n-x)/(n.gcd x))) :
    (N:ℝ)/L * (weightX n x / 2) ≤
      (((range N).filter fun y => y%L = a%L ∧ (n.gcd x).Coprime y ∧
        ¬ ((n-x)/(n.gcd x)) ∣ y).card:ℝ) + 512 * (n:ℝ)^(1/3:ℝ) := by
  let g := n.gcd x
  let l := (n-x)/g
  have hg : g ∣ n := Nat.gcd_dvd_left n x
  have hgx : g ∣ x := Nat.gcd_dvd_right n x
  have hg0 := Nat.pos_of_dvd_of_pos hg (NeZero.pos n)
  have hl : l ≠ 1 := by
    intro he
    have hh : l*g = n-x := Nat.div_mul_cancel (Nat.dvd_sub hg hgx)
    rw [he,one_mul] at hh
    have := Nat.le_of_dvd hx0 hgx
    omega
  let p := l.minFac
  have hp : p.Prime := Nat.minFac_prime hl
  have hpl : p ∣ l := Nat.minFac_dvd l
  let P := (insert p g.primeFactors).filter (fun q => ¬ q ∣ L)
  have hP (q : ℕ) (hq : q ∈ P) : q.Prime ∧ ¬ q ∣ L := by
    obtain ⟨hq,hn⟩ := mem_filter.mp hq
    refine ⟨?_,hn⟩
    rcases mem_insert.mp hq with rfl|h
    · exact hp
    exact Nat.prime_of_mem_primeFactors h
  let Y := (range N).filter fun y => y%L = a%L ∧ g.Coprime y ∧ ¬ l ∣ y
  have hsub : sift N L a P ⊆ Y := by
    intro y hy
    obtain ⟨hy,he,hs⟩ := mem_filter.mp hy
    have avoid (q : ℕ) (hq : q ∈ insert p g.primeFactors) : ¬ q ∣ y := by
      intro hd
      by_cases hqL : q ∣ L
      · have hqa : q ∣ a := by
          rw [← Nat.dvd_mod_iff hqL,← he,Nat.dvd_mod_iff hqL]
          exact hd
        rcases mem_insert.mp hq with hqp|h
        · subst q
          exact (ha _ hp hqL hqa).2 hpl
        exact (ha _ (Nat.prime_of_mem_primeFactors h) hqL hqa).1
          (Nat.dvd_of_mem_primeFactors h)
      exact hs _ (mem_filter.mpr ⟨hq,hqL⟩) hd
    refine mem_filter.mpr ⟨hy,he,?_,fun h => avoid p (mem_insert_self ..) (hpl.trans h)⟩
    by_contra h
    obtain ⟨q,hq,hg',hy'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact avoid q (mem_insert_of_mem (hq.mem_primeFactors hg' hg0.ne')) hy'
  have hsize : #P ≤ #n.primeFactors + 1 :=
    (card_filter_le ..).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right (card_le_card (Nat.primeFactors_mono hg (NeZero.ne n))) _))
  have hweight : weightX n x / 2 ≤ mass P := extra_prime hp
  have hh := (abs_le.mp (estimate (N := N) (a := a) hL hP)).1
  have herr := Sieve.error n hsize
  have hy : (#(sift N L a P) : ℝ) ≤ #Y := by exact_mod_cast card_le_card hsub
  refine (mul_le_mul_of_nonneg_left hweight (by positivity : (0:ℝ) ≤ N/L)).trans ?_
  change (N:ℝ)/L * mass P ≤ #Y + _
  linarith only [hh,herr,hy]

end CoprimeThirds
