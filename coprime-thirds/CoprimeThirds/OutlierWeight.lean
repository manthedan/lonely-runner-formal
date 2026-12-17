module

public import CoprimeThirds.OutlierCountLoss
public import CoprimeThirds.MomentAbsorption

/-! # From a count on a progression to a bound for the weight

For a missing label below half the degree, the interval of possible
companions contains at least half the degree. Negation exchanges the
two halves and preserves the weight.
-/

@[expose] public section
namespace CoprimeThirds.CoverLower
open Finset Filter

variable {n L : ℕ} [NeZero n] {A S : Finset (ZMod n)}

lemma weight_neg (x : ZMod n) [NeZero x] : weightX n (-x).val = weightX n x.val := by
  have he : n.gcd (n - x.val) = n.gcd x.val := by
    rw [← Nat.gcd_sub_self_left (Nat.sub_le n x.val),Nat.sub_sub_self x.val_lt.le,
      Nat.gcd_sub_self_right x.val_lt.le,Nat.gcd_comm]
  rw [ZMod.val_neg_of_ne_zero,weightX,weightX,he]

lemma test_weight {x : ℕ} (hL : 0 < L) (hx : 2*x < n)
    (hc : (outlierCost n:ℝ) ≤ (n:ℝ)^(1/3:ℝ))
    (hm : #S ≤ #A + 1)
    (ht : ((n-x:ℕ):ℝ)/L * (weightX n x / 2) ≤
      2 * (#(S \ A):ℝ) + outlierCost n + 512 * (n:ℝ)^(1/3:ℝ)) :
    weightX n x ≤ 2060 * (L:ℝ) * ((#(A \ S):ℝ)/n + (n:ℝ)^(-(2/3:ℝ))) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hw := weightX_pos n x
  have hhalf : (n:ℝ) ≤ 2*((n-x:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 2*(n-x) by omega)
  have hm' : (#(S \ A):ℝ) ≤ #(A \ S) + 1 := by
    have hs := card_sdiff_add_card_inter S A
    have ha := card_sdiff_add_card_inter A S
    rw [inter_comm] at ha
    exact_mod_cast (show #(S \ A) ≤ #(A \ S) + 1 by omega)
  have hp : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast NeZero.pos n) (by norm_num)
  have hmain : ((n-x:ℕ):ℝ)/L * (weightX n x / 2) ≤
      515 * ((#(A \ S):ℝ) + (n:ℝ)^(1/3:ℝ)) := by
    linarith only [ht,hc,hm',hp,Nat.cast_nonneg (α := ℝ) (#(A \ S))]
  have hscale : ((n-x:ℕ):ℝ) * weightX n x ≤
      1030 * L * ((#(A \ S):ℝ) + (n:ℝ)^(1/3:ℝ)) := by
    field_simp at hmain
    linarith only [hmain]
  apply le_of_mul_le_mul_right _ hn
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ hn.ne',
    show (n:ℝ)^(-(2/3:ℝ)) * n = (n:ℝ)^(1/3:ℝ) by
      rw [show (1/3:ℝ) = -(2/3:ℝ)+1 by norm_num,Real.rpow_add hn,Real.rpow_one]]
  linarith only [hscale,mul_le_mul_of_nonneg_right hhalf hw.le]

lemma both_halves (ho : Odd n) (hz : 0 ∉ A) (ha : Symmetric A) (hs : Symmetric S)
    (w : ℝ) (h : ∀ x : ℕ, 0 < x → 2*x < n → (x : ZMod n) ∈ A →
      (x : ZMod n) ∉ S → weightX n x ≤ w) :
    ∀ x ∈ A \ S, weightX n x.val ≤ w := by
  intro x hx
  obtain ⟨hax,hsx⟩ := mem_sdiff.mp hx
  have : NeZero x := ⟨fun he => hz (he ▸ hax)⟩
  have hpos := ZMod.val_pos.mpr (NeZero.ne x)
  by_cases hh : 2*x.val < n
  · exact h x.val hpos hh (by simpa using hax) (by simpa using hsx)
  rw [← weight_neg x]
  apply h
  · rw [ZMod.val_neg_of_ne_zero]
    have := x.val_lt
    omega
  · rw [ZMod.val_neg_of_ne_zero]
    have := Nat.odd_iff.mp ho
    omega
  · rw [ZMod.natCast_zmod_val]
    exact ha _ hax
  · rw [ZMod.natCast_zmod_val]
    exact fun hh => hsx (by simpa using hs _ hh)

end CoprimeThirds.CoverLower
