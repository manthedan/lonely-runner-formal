module

public import Mathlib

/-! # The number of available tests at a midpoint

Inclusion-exclusion is performed one prime at a time. The loss is at most
one for each squarefree divisor of the tested modulus, hence at most
the square root of the midpoint since every prime involved exceeds three. -/

@[expose] public section
namespace EvenCubes.Midpoint
open Finset

noncomputable def rho (n y : ℕ) : ℝ :=
  ∏ p ∈ (n.gcd y).primeFactors, (1 - 1 / (p : ℝ))

def tests (n y : ℕ) : Finset ℕ :=
  (range y).filter fun x => x % 2 = 1 ∧ 3 ∣ x ∧ x.Coprime (n.gcd y)

private def sift (y : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range y).filter fun x => x % 2 = 1 ∧ 3 ∣ x ∧ ∀ p ∈ S, ¬p ∣ x

private theorem sift_empty (y : ℕ) : #(sift y ∅) = (y+2)/6 := by
  rw [← card_range ((y+2)/6)]
  refine card_bij' (fun x _ => x/6) (fun k _ => 6*k+3) ?_ ?_ ?_ ?_
  · intro x hx
    simp [sift] at hx ⊢
    omega
  · intro k hk
    rw [mem_range] at hk
    simp [sift]
    omega
  · intro x hx
    simp [sift] at hx
    omega
  · intro k _
    omega

private theorem sift_step {p y : ℕ} {S : Finset ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hps : p ∉ S) (hS : ∀ q ∈ S, q.Prime) :
    #(sift (p*y) (insert p S)) + #(sift y S) = #(sift (p*y) S) := by
  have hf : sift (p*y) (insert p S) = (sift (p*y) S).filter fun x => ¬p ∣ x := by
    ext x
    simp only [sift,mem_filter,forall_mem_insert]
    tauto
  have hmul (x : ℕ) : p*x ∈ sift (p*y) S ↔ x ∈ sift y S := by
    have hq (q : ℕ) (hq : q ∈ S) : q ∣ p*x ↔ q ∣ x := by
      rw [(hS q hq).dvd_mul, hp.dvd_iff_eq (hS q hq).ne_one]
      simp [show p ≠ q from fun he => hps (he.symm ▸ hq)]
    have h2 : (p*x) % 2 = x % 2 := by
      have h := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left (by omega))
      rw [Nat.mul_mod,h,one_mul,Nat.mod_mod]
    have h3 : 3 ∣ p*x ↔ 3 ∣ x := by
      rw [Nat.prime_three.dvd_mul, hp.dvd_iff_eq (by decide : 3 ≠ 1)]
      omega
    simp only [sift, mem_filter, mem_range, Nat.mul_lt_mul_left hp.pos,h2,h3]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun q => forall_congr' fun h => not_congr (hq q h)
  have he : #(sift y S) = #((sift (p*y) S).filter fun x => p ∣ x) := by
    apply card_bij (fun x _ => p*x)
    · exact fun x hx => mem_filter.mpr ⟨(hmul x).mpr hx,dvd_mul_right ..⟩
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro z hz
      obtain ⟨hz,x,rfl⟩ := mem_filter.mp hz
      exact ⟨x,(hmul x).mp hz,rfl⟩
  rw [hf,he,add_comm,card_filter_add_card_filter_not]

private theorem sift_error (S : Finset ℕ) (y : ℕ) (hy : 0 < y)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ p ∣ y) :
    |(y : ℝ) * (∏ p ∈ S, (1 - 1 / (p : ℝ))) - 6 * #(sift y S)| ≤ 6 * 2 ^ #S ∧
      4 ^ #S ≤ y := by
  induction S using Finset.induction_on generalizing y with
  | empty =>
    simp only [card_empty, pow_zero, prod_empty, mul_one, sift_empty,abs_le]
    have h₁ : 6 * ((y+2)/6) ≤ y+2 := by omega
    have h₂ : y ≤ 6 * ((y+2)/6) + 6 := by omega
    have h₃ := Nat.cast_le (α := ℝ) |>.mpr h₁
    have h₄ := Nat.cast_le (α := ℝ) |>.mpr h₂
    push_cast at h₃ h₄
    exact ⟨⟨by linarith,by linarith⟩,hy⟩
  | @insert p S hpS ih =>
    rw [forall_mem_insert] at hs
    obtain ⟨⟨hp,h5,k,rfl⟩,hs⟩ := hs
    have hk : 0 < k := Nat.pos_of_mul_pos_left hy
    have hs' (q : ℕ) (hq : q ∈ S) : q.Prime ∧ 5 ≤ q ∧ q ∣ k := by
      obtain ⟨h,h5,hdiv⟩ := hs q hq
      rw [h.dvd_mul,hp.dvd_iff_eq h.ne_one] at hdiv
      exact ⟨h,h5,hdiv.resolve_left (fun he => hpS (he.symm ▸ hq))⟩
    obtain ⟨h₁,_⟩ := ih _ hy hs
    obtain ⟨h₂,h₃⟩ := ih _ hk hs'
    rw [card_insert_of_notMem hpS, prod_insert hpS, pow_succ, pow_succ]
    refine ⟨?_,?_⟩
    · let R := ∏ q ∈ S, (1 - 1 / (q : ℝ))
      have hc := congrArg (Nat.cast : ℕ → ℝ) (sift_step (y := k) hp h5 hpS (fun q h => (hs q h).1))
      push_cast at hc
      have he : ((p*k : ℕ) : ℝ) * ((1 - 1 / (p : ℝ)) * R) - 6 * #(sift (p*k) (insert p S)) =
          (((p*k : ℕ) : ℝ) * R - 6 * #(sift (p*k) S)) - (k * R - 6 * #(sift k S)) := by
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [← hc,Nat.cast_mul]
        field_simp
        ring
      rw [he]
      exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
    · rw [mul_comm]
      exact Nat.mul_le_mul (by omega) h₃

theorem tests_lower {n y : ℕ} (hy : 0 < y) (hyn : y ≤ n) (ho : y % 2 = 1) (h3 : ¬3 ∣ y) :
    (y : ℝ) * rho n y ≤ 6 * #(tests n y) + 6 * Real.sqrt n := by
  let S := (n.gcd y).primeFactors
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 5 ≤ p ∧ p ∣ y := by
    obtain ⟨h,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    have hd := hdiv.trans (Nat.gcd_dvd_right _ _)
    refine ⟨h,?_,hd⟩
    have h₂ := h.two_le
    have h₃ := h.eq_two_or_odd'
    rw [Nat.odd_iff] at h₃
    by_contra! hlt
    interval_cases p <;> omega
  have he : sift y S = tests n y := by
    ext x
    have hc : (∀ p ∈ S, ¬ p ∣ x) ↔ x.Coprime (n.gcd y) := by
      have h0 := (Nat.gcd_pos_of_pos_right n hy).ne'
      constructor
      · intro ht
        by_contra h
        obtain ⟨p,hp,hx,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
        exact ht p (Nat.mem_primeFactors.mpr ⟨hp,hd,h0⟩) hx
      · intro h p hp hx
        obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.not_coprime_of_dvd_of_dvd h₁.one_lt hx h₂ h
    simp only [sift,tests,mem_filter,hc]
  obtain ⟨h₁,h₂⟩ := sift_error S y hy hs
  have hpow : (2 : ℝ) ^ #S ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul,mul_comm, pow_mul]
    norm_num
    exact_mod_cast h₂.trans hyn
  rw [he] at h₁
  unfold rho
  linarith only [le_trans (le_abs_self _) h₁, hpow]

end EvenCubes.Midpoint
