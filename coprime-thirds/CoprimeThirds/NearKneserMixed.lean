module

public import CoprimeThirds.NearKneser

/-! # The two-one-one pattern for a mixed triple

Two of the original fibers have a common lower density bound. Thus
if the first trimmed fiber occupied just one lift, one of the others
would do so as well, contradicting the sum of the lower bounds.
-/

@[expose] public section
namespace CoprimeThirds.Rank.Nine
open Finset
open scoped Pointwise

variable {n m : ℕ} [NeZero n] [NeZero m] {A X Y Z : Finset (ZMod n)} {i j : ZMod m}
  {a b ε : ℝ}

omit [NeZero n] [NeZero m] in
lemma scale (hd : 3*m ∣ n) (hm : m ∣ n) : 3*(n/(3*m)) = n/m := by
  rw [mul_comm 3 m,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel']
  exact (Nat.dvd_div_iff_mul_dvd hm).mpr ((mul_comm 3 m) ▸ hd)

def GoodLift (A : Finset (ZMod n)) (hd : 3*m ∣ n) (hm : m ∣ n) (ε : ℝ)
    (i : ZMod m) (k : ℕ) : Prop :=
  ∃ X ⊆ fiber A hm i, (#(fiber A hm i) : ℝ) ≤ #X + ε * (↑(n/m : ℕ) : ℝ) ∧
    #(labels hd X) = k ∧ 10*(k*(n/(3*m))) ≤ 10*#X + n/(3*m)

private lemma lower (hm : m ∣ n) (hsmall : ε ≤ 1/1000) (ha : 0.15 ≤ a)
    (hi : a ≤ density A hm i)
    (hx : (#(fiber A hm i) : ℝ) ≤ #X + ε * (↑(n/m : ℕ) : ℝ)) :
    X.Nonempty ∧ (a - 1/1000)*(↑(n/m : ℕ) : ℝ) ≤ #X := by
  have hp := divisor_pos hm
  rw [density,le_div_iff₀ hp] at hi
  have h := mul_le_mul_of_nonneg_right hsmall hp.le
  refine ⟨card_pos.mp ?_,by linarith only [hi,h,hx]⟩
  have hpos : (0:ℝ) < #X := by
    linarith only [hi,h,hx,mul_pos (by linarith : 0 < a - 1/1000) hp]
  exact_mod_cast hpos

private lemma mass (hm : m ∣ n) (hs : 1.32 ≤ a+2*b)
    (hx : (a-1/1000)*(↑(n/m : ℕ) : ℝ) ≤ #X)
    (hy : (b-1/1000)*(↑(n/m : ℕ) : ℝ) ≤ #Y)
    (hz : (b-1/1000)*(↑(n/m : ℕ) : ℝ) ≤ #Z) :
    13*(n/m) < 10*(#X + #Y + #Z) ∧
      ((3*#Y ≤ n/m ∨ 3*#Z ≤ n/m) → n/m < 3*#X) := by
  have hp := divisor_pos hm
  have h := mul_le_mul_of_nonneg_right hs hp.le
  constructor
  · have hh : 13*(↑(n/m : ℕ) : ℝ) < 10*((#X:ℝ) + #Y + #Z) := by
      linarith only [hp,h,hx,hy,hz]
    exact_mod_cast hh
  rintro (h'|h')
  · have hh : (3:ℝ)*#Y ≤ (↑(n/m : ℕ) : ℝ) := by exact_mod_cast h'
    have hv : (↑(n/m : ℕ) : ℝ) < (3:ℝ)*#X := by linarith only [hp,h,hx,hy,hh]
    exact_mod_cast hv
  have hh : (3:ℝ)*#Z ≤ (↑(n/m : ℕ) : ℝ) := by exact_mod_cast h'
  have hv : (↑(n/m : ℕ) : ℝ) < (3:ℝ)*#X := by linarith only [hp,h,hx,hz,hh]
  exact_mod_cast hv

omit [NeZero n] [NeZero m] in
private lemma labels_pos (hd : 3*m ∣ n) (hx : X.Nonempty) : 0 < #(labels hd X) :=
  card_pos.mpr (hx.image _)

lemma mixed (ho : Odd n) (hd : 3*m ∣ n) (hm : m ∣ n) (hsmall : ε ≤ 1/1000)
    (ha : 0.15 ≤ a) (hb : 0.15 ≤ b) (hs : 1.32 ≤ a + 2*b)
    (ht : Trimmed A hm ε) (hc : Nat.Coprime (i.val.gcd j.val) m)
    (hi : a ≤ density A hm i) (hj : b ≤ density A hm j)
    (hk : b ≤ density A hm (i+j)) :
    GoodLift A hd hm ε i 2 ∧ GoodLift A hd hm ε j 1 := by
  obtain ⟨X,hX,Y,hY,Z,hZ,hdis,hx,hy,hz⟩ := ht _ _ hc
  obtain ⟨hx₁,hx₂⟩ := lower hm hsmall ha hi hx
  obtain ⟨hy₁,hy₂⟩ := lower hm hsmall hb hj hy
  obtain ⟨hz₁,hz₂⟩ := lower hm hsmall hb hk hz
  obtain ⟨hh,hc'⟩ := mass hm hs hx₂ hy₂ hz₂
  have hu := near_kneser ho hd hm hx₁ hy₁ hz₁
    (i := i) (j := j) (fun _ h => (mem_filter.mp (hX h)).2)
    (fun _ h => (mem_filter.mp (hY h)).2)
    (fun _ h => (mem_filter.mp (hZ h)).2) hdis (by omega)
  have hx₃ := labels_pos hd hx₁
  have hy₃ := labels_pos hd hy₁
  have hz₃ := labels_pos hd hz₁
  have hcap (W : Finset (ZMod n)) (h : #(labels hd W) = 1) : 3*#W ≤ n/m := by
    simpa only [h,one_mul] using labels_cap hd W
  have hv : 3*#X > n/m := by
    apply hc'
    rcases (show #(labels hd Y) = 1 ∨ #(labels hd Z) = 1 by omega) with h|h
    · exact .inl (hcap _ h)
    exact .inr (hcap _ h)
  have hX' : #(labels hd X) = 2 := by
    by_contra h
    exact hv.not_ge (hcap _ (by omega))
  have hY' : #(labels hd Y) = 1 := by omega
  have hZ' : #(labels hd Z) = 1 := by omega
  have hx₄ := labels_cap hd X
  rw [hX'] at hx₄
  have := hcap _ hY'
  have := hcap _ hZ'
  have := scale hd hm
  exact ⟨⟨X,hX,hx,hX',by omega⟩,⟨Y,hY,hy,hY',by omega⟩⟩

end CoprimeThirds.Rank.Nine
