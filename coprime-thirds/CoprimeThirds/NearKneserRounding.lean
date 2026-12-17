module

public import CoprimeThirds.NearKneserLift

/-! # Rounding a nearly extremal profile

Every multiple of three can be paired with one and every nonmultiple
with three. This reaches each residue using only primitive mixed pairs.
The high-density lifts are defined intrinsically, so their total loss
is obtained just by summing the local estimates.
-/

@[expose] public section
namespace CoprimeThirds.Rank.Nine
open Finset

variable {n m : ℕ} [NeZero n] [NeZero m] {A : Finset (ZMod n)}

omit [NeZero n] [NeZero m] in
private lemma three_primitive {j : ZMod m} (hj : ¬3 ∣ j.val) :
    Nat.Coprime ((3 : ZMod m).val.gcd j.val) m := by
  by_contra h
  obtain ⟨p,hp,hp',hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hp'
  rw [show (3 : ZMod m) = ((3:ℕ) : ZMod m) by norm_num,
    ZMod.val_natCast,Nat.dvd_mod_iff hm] at h₁
  exact hj (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h₁) ▸ h₂)

lemma all_lifts (ho : Odd n) (hd : 3*m ∣ n) (hm : m ∣ n) (h3 : 3 ∣ m)
    {ε a b : ℝ} (hsmall : ε ≤ 1/1000) (ha : 0.15 ≤ a) (hb : 0.15 ≤ b) (hs : 1.32 ≤ a + 2*b)
    (hden : ∀ i : ZMod m, (if 3 ∣ i.val then a else b) ≤ density A hm i)
    (ht : Trimmed A hm ε) (i : ZMod m) :
    GoodLift A hd hm ε i (if 3 ∣ i.val then 2 else 1) := by
  have step (x y : ZMod m) (hx : 3 ∣ x.val) (hy : ¬3 ∣ y.val)
      (hc : Nat.Coprime (x.val.gcd y.val) m) :
      GoodLift A hd hm ε x 2 ∧ GoodLift A hd hm ε y 1 := by
    have hz : ¬3 ∣ (x+y).val := by
      rw [ZMod.val_add,Nat.dvd_mod_iff h3,← Nat.dvd_add_iff_right hx]
      exact hy
    exact mixed ho hd hm hsmall ha hb hs ht hc
      (by simpa only [ite_eq_left hx] using hden x)
      (by simpa only [ite_eq_right hy] using hden y)
      (by simpa only [ite_eq_right hz] using hden (x+y))
  have : Fact (1 < m) := ⟨by have := Nat.le_of_dvd (NeZero.pos m) h3; omega⟩
  split
  next hi => exact (step i 1 hi (by rw [ZMod.val_one]; decide)
    (by simp [ZMod.val_one])).1
  next hi =>
    refine (step 3 i ?_ hi (three_primitive hi)).2
    rw [show (3 : ZMod m) = ((3:ℕ) : ZMod m) by norm_num,
      ZMod.val_natCast,Nat.dvd_mod_iff h3]

theorem rounding (ho : Odd n) (hd : 3*m ∣ n) (hm : m ∣ n) (h3 : 3 ∣ m)
    {ε a b : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1/1000)
    (ha : 0.15 ≤ a) (hb : 0.15 ≤ b) (hs : 1.32 ≤ a + 2*b)
    (hden : ∀ i : ZMod m, (if 3 ∣ i.val then a else b) ≤ density A hm i)
    (ht : Trimmed A hm ε) :
    (∀ i : ZMod m, #(fiber (high A hd) (dvd_mul_left m 3) i) = if 3 ∣ i.val then 2 else 1) ∧
      ((A.filter fun x => ZMod.castHom hd (ZMod (3*m)) x ∉ high A hd).card : ℝ) ≤ ε*n := by
  have h := fun i => GoodLift.count hd hm hsmall (all_lifts ho hd hm h3 hsmall ha hb hs hden ht i)
  refine ⟨fun i => (h i).1,?_⟩
  have ht' := sum_le_sum (s := univ) (fun i _ => (h i).2)
  unfold fiber at ht'
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,
    filter_true_of_mem (fun _ _ => mem_univ _),sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    mul_left_comm] at ht'
  exact ht'.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.mul_div_le n m) hε.le)

end CoprimeThirds.Rank.Nine
