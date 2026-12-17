module

public import CoprimeThirds.Multiples

/-! # Every listed example at an odd multiple of three -/

@[expose] public section
namespace CoprimeThirds
open Finset

/-- At order three all singletons are allowed, including the zero class. -/
lemma singleton_three (A : Finset (ZMod 3)) (h : A.card = 1) : Free A := by
  obtain ⟨z,rfl⟩ := card_eq_one.mp h
  intro x hx y hy hz
  simp only [mem_singleton] at hx hy hz
  subst x y
  have hzero : z = 0 := add_left_cancel (hz.trans (add_zero z).symm)
  subst z
  decide

theorem listed_odd {n : ℕ} [NeZero n] (ho : Odd n) (hd : 3 ∣ n)
    {A : Finset (ZMod n)} (h : Listed A) : Free A ∧ A.card = bound n := by
  have hn : ¬ 2 ∣ n := by rw [Nat.odd_iff] at ho; omega
  rw [Listed,ite_eq_right hn] at h
  rw [bound,ite_eq_right hn]
  by_cases h15 : 15 ∣ n
  · rw [ite_eq_left h15] at h ⊢
    rw [h]
    exact (two_factors_result hd ((by decide : 5 ∣ 15).trans h15)
      Nat.prime_three Nat.prime_five (by decide)).2
  rw [ite_eq_right h15] at h ⊢
  by_cases h9 : 9 ∣ n
  · rw [ite_eq_left h9] at h ⊢
    obtain ⟨u,hu,rfl⟩ := h
    exact (nine_result h9 hu).2
  rw [ite_eq_right h9] at h ⊢
  by_cases h3 : n = 3
  · rw [ite_eq_left h3] at h ⊢
    subst n
    exact ⟨singleton_three A h,h⟩
  rw [ite_eq_right h3] at h ⊢
  rw [ite_eq_left hd,h]
  have hn1 : n / 3 ≠ 1 := by omega
  have hq := Nat.minFac_prime hn1
  have h3q := (Nat.dvd_div_iff_mul_dvd hd).mp (Nat.minFac_dvd (n/3))
  have hne : 3 ≠ (n/3).minFac := by
    intro he
    rw [← he] at h3q
    exact h9 h3q
  exact (two_factors_result hd ((dvd_mul_left _ _).trans h3q) Nat.prime_three hq hne).2

end CoprimeThirds
