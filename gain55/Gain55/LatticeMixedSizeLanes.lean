module

public import Gain55.LatticeMixedTree

@[expose] public section

/-!
Arithmetic with a vector of natural numbers packed into one number, in lanes of s bits. A product
of two such numbers contains the dot product in one lane, and one multiplication followed by a mask
gives the floors of all multiples of a fraction. Used for the finite sizes of (20b).
-/

open Finset
namespace LonelyRunner.Gain55

/-- The number with entry f t in lane t < n, where a lane has s bits. -/
def sizeLanes (s : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ t ∈ range n, f t*2^(s*t)

variable {s : ℕ} {f g : ℕ → ℕ}

theorem sizeLanes_succ (s : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    sizeLanes s f (n+1) = sizeLanes s f n + f n*2^(s*n) := sum_range_succ _ _

theorem sizeLanes_congr {n : ℕ} (h : ∀ t < n, f t = g t) : sizeLanes s f n = sizeLanes s g n :=
  sum_congr rfl fun t ht => by rw [h t (mem_range.mp ht)]

theorem sizeLanes_add (s : ℕ) (f : ℕ → ℕ) (k m : ℕ) :
    sizeLanes s f (k+m) = sizeLanes s f k + 2^(s*k)*sizeLanes s (fun t => f (k+t)) m := by
  unfold sizeLanes
  rw [sum_range_add, mul_sum]
  congr 1
  exact sum_congr rfl fun t _ => by rw [mul_add, pow_add]; ring

theorem sizeLanes_lt {n : ℕ} (h : ∀ t < n, f t < 2^s) : sizeLanes s f n < 2^(s*n) := by
  induction n with
  | zero => simp [sizeLanes]
  | succ n ih =>
    have h₁ := ih fun t ht => h t (by omega)
    have h₂ : (f n+1)*2^(s*n) ≤ 2^s*2^(s*n) := Nat.mul_le_mul_right _ (h n (by omega))
    rw [sizeLanes_succ, mul_add, mul_one, pow_add, mul_comm (2^(s*n))]
    rw [add_mul, one_mul] at h₂
    omega

/-- A block of lanes, by one division and one remainder. -/
theorem sizeLanes_block {n k m : ℕ} (hkm : k+m ≤ n) (h : ∀ t < n, f t < 2^s) :
    sizeLanes s f n/2^(s*k) % 2^(s*m) = sizeLanes s (fun t => f (k+t)) m := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [add_assoc, sizeLanes_add, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (sizeLanes_lt fun t ht => h t (by omega)), zero_add, sizeLanes_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (sizeLanes_lt fun t ht => h _ (by omega))]

/-- One lane. -/
theorem sizeLanes_get {n k : ℕ} (hk : k < n) (h : ∀ t < n, f t < 2^s) :
    sizeLanes s f n/2^(s*k) % 2^s = f k := by
  have := sizeLanes_block (m := 1) (by omega : k+1 ≤ n) h
  rw [mul_one] at this
  rw [this]
  simp [sizeLanes]

theorem sizeLanes_sub {n : ℕ} (h : ∀ t < n, g t ≤ f t) :
    sizeLanes s f n - sizeLanes s g n = sizeLanes s (fun t => f t-g t) n := by
  unfold sizeLanes
  rw [Nat.sub_eq_iff_eq_add (sum_le_sum fun t ht => Nat.mul_le_mul_right _ (h t (mem_range.mp ht))),
    ← sum_add_distrib]
  exact sum_congr rfl fun t ht => by rw [← add_mul, Nat.sub_add_cancel (h t (mem_range.mp ht))]

theorem sizeLanes_sum {ι : Type*} (S : Finset ι) (w : ι → ℕ) (e : ι → ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ S, w i*sizeLanes s (e i) n = sizeLanes s (fun t => ∑ i ∈ S, w i*e i t) n := by
  unfold sizeLanes
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring

/-! ### The product -/

/-- The lane L-1 of a product with one factor reversed is the dot product. -/
theorem sizeLanes_dot {L : ℕ} {v y : ℕ → ℕ} (hL : 0 < L)
    (h : (∑ t ∈ range L, v t)*(∑ t ∈ range L, y t) < 2^s) :
    (∑ t ∈ range L, v t*2^(s*(L-(t+1))))*sizeLanes s y L/2^(s*(L-1)) % 2^s =
      ∑ t ∈ range L, v t*y t := by
  set B := 2^s with hB
  have hB0 : 0 < B := by positivity
  set I := range L ×ˢ range L
  have hS : (∑ t ∈ range L, v t)*(∑ t ∈ range L, y t) = ∑ p ∈ I, v p.1*y p.2 := by
    rw [sum_mul_sum, sum_product]
  rw [hS] at h
  set low : ℕ × ℕ → ℕ := fun p => if p.2 < p.1 then v p.1*y p.2*B^(L-(p.1+1)+p.2) else 0
  set mid : ℕ × ℕ → ℕ := fun p => if p.2 = p.1 then v p.1*y p.2 else 0
  set high : ℕ × ℕ → ℕ := fun p => if p.1 < p.2 then v p.1*y p.2*B^(p.2-p.1-1) else 0
  have e : (∑ t ∈ range L, v t*2^(s*(L-(t+1))))*sizeLanes s y L =
      ∑ p ∈ I, low p + B^(L-1)*(∑ p ∈ I, mid p + B*∑ p ∈ I, high p) := by
    rw [sizeLanes, sum_mul_sum, ← sum_product', mul_sum, ← sum_add_distrib, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    rw [mem_range] at h₁ h₂
    have e₀ : v p.1*2^(s*(L-(p.1+1)))*(y p.2*2^(s*p.2)) = v p.1*y p.2*B^(L-(p.1+1)+p.2) := by
      rw [pow_add, hB, ← pow_mul, ← pow_mul]; ring
    rw [e₀]
    dsimp only [low, mid, high]
    rcases lt_trichotomy p.2 p.1 with h₃|h₃|h₃
    · simp [h₃, h₃.ne, h₃.le]
    · rw [ite_eq_right (by omega), ite_eq_left h₃, ite_eq_right (by omega),
        show L-(p.1+1)+p.2 = L-1 by omega]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h₃,
        show L-(p.1+1)+p.2 = L-1+1+(p.2-p.1-1) by omega, pow_add, pow_add]
      ring
  have hlow : ∑ p ∈ I, low p < B^(L-1) := by
    have : (∑ p ∈ I, low p)*B ≤ (∑ p ∈ I, v p.1*y p.2)*B^(L-1) := by
      rw [sum_mul, sum_mul]
      refine sum_le_sum fun p hp => ?_
      have h₁ := mem_range.mp (mem_product.mp hp).1
      dsimp only [low]
      split_ifs with h₃
      · rw [mul_assoc, ← pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB0 (by omega))
      · simp
    have h₄ : (∑ p ∈ I, v p.1*y p.2)*B^(L-1) < B*B^(L-1) :=
      Nat.mul_lt_mul_of_pos_right h (by positivity)
    exact Nat.lt_of_mul_lt_mul_right ((this.trans_lt h₄).trans_eq (mul_comm _ _))
  have hmid : ∑ p ∈ I, mid p = ∑ t ∈ range L, v t*y t := by
    rw [sum_product]
    refine sum_congr rfl fun t ht => ?_
    simp only [mid]
    rw [sum_ite_eq' _ t, ite_eq_left ht]
  have hmid' : ∑ p ∈ I, mid p < B := lt_of_le_of_lt (sum_le_sum fun p _ => by
    dsimp only [mid]; split_ifs <;> omega) h
  rw [pow_mul, ← hB, e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid', hmid]

/-! ### All floors at once -/

theorem sizeLanes_testBit {n : ℕ} (hs : 0 < s) (h : ∀ t < n, f t < 2^s) (b : ℕ) :
    (sizeLanes s f n).testBit b = (decide (b/s < n) && (f (b/s)).testBit (b%s)) := by
  induction n with
  | zero => simp [sizeLanes]
  | succ n ih =>
    rw [sizeLanes_succ, add_comm, mul_comm,
      Nat.testBit_two_pow_mul_add _ (sizeLanes_lt fun t ht => h t (by omega)),
      ih fun t ht => h t (by omega)]
    have e := Nat.div_add_mod b s
    have hr := Nat.mod_lt b hs
    split_ifs with hb
    · have : b/s < n := by rwa [Nat.div_lt_iff_lt_mul hs, mul_comm]
      simp [this, this.trans (Nat.lt_succ_self n)]
    · have h₁ : n ≤ b/s := by rw [Nat.le_div_iff_mul_le hs, mul_comm]; omega
      rcases h₁.eq_or_lt with h₂|h₂
      · have : b-s*n = b%s := by rw [h₂]; omega
        rw [this, ← h₂]; simp
      · have h₃ : 2^s ≤ 2^(b-s*n) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have := Nat.mul_le_mul_left s h₂
          rw [Nat.mul_succ] at this
          omega
        rw [Nat.testBit_lt_two_pow ((h n (by omega)).trans_le h₃)]
        simp [show ¬ b/s < n+1 by omega]

/-- Shift by 30 bits and mask to 14 bits in every lane. -/
theorem sizeLanes_mask {n : ℕ} (hs : 44 ≤ s) (h : ∀ t < n, f t < 2^44) :
    (sizeLanes s f n >>> 30) &&& sizeLanes s (fun _ => 16383) n =
      sizeLanes s (fun t => f t/2^30) n := by
  have hs0 : 0 < s := by omega
  have hp : 2^44 ≤ 2^s := Nat.pow_le_pow_right (by norm_num) hs
  have hd : ∀ t < n, f t/2^30 < 2^14 := fun t ht => by
    rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_add]; exact h t ht
  have hp' : 2^14 ≤ 2^s := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine Nat.eq_of_testBit_eq fun b => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
    sizeLanes_testBit hs0 fun t ht => (h t ht).trans_le hp,
    sizeLanes_testBit hs0 fun t _ => lt_of_lt_of_le (by norm_num) hp',
    sizeLanes_testBit hs0 fun t ht => (hd t ht).trans_le hp',
    show (16383:ℕ) = 2^14-1 by norm_num, Nat.testBit_two_pow_sub_one]
  have e := Nat.div_add_mod b s
  by_cases hb : b/s < n
  · by_cases hr : b%s < 14
    · have h₀ : 30+b = s*(b/s)+(b%s+30) := by omega
      have h₁ : (30+b)/s = b/s := by
        rw [h₀, Nat.mul_add_div hs0, Nat.div_eq_of_lt (by omega : b%s+30 < s), add_zero]
      have h₂ : (30+b)%s = b%s+30 := by
        rw [h₀, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [h₁, h₂, Nat.testBit_div_two_pow]
      simp [hb, hr]
    · rw [Nat.testBit_lt_two_pow ((hd _ hb).trans_le (Nat.pow_le_pow_right (by norm_num)
        (not_lt.mp hr)))]
      simp [hr]
  · simp [hb]

/-- The rounded-up quotient P gives the exact floors of q t/Q. -/
theorem size_floor {q Q t : ℕ} (hQ : 0 < Q) (ht : Q*t < 2^30) :
    (q*2^30/Q+1)*t/2^30 = q*t/Q := by
  have h₁ := Nat.div_mul_le_self (q*2^30) Q
  have h₂ := Nat.lt_div_mul_add (a := q*2^30) hQ
  have h₃ := Nat.div_mul_le_self (q*t) Q
  have h₄ := Nat.lt_div_mul_add (a := q*t) hQ
  generalize q*2^30/Q = P at h₁ h₂ ⊢
  generalize q*t/Q = v at h₃ h₄ ⊢
  rw [Nat.div_eq_iff (by norm_num)]
  constructor
  · refine Nat.le_of_mul_le_mul_right ?_ hQ
    nlinarith [Nat.mul_le_mul_right t h₂.le, Nat.mul_le_mul_right (2^30) h₃]
  · have h₅ : (P+1)*t < (v+1)*2^30 := by
      refine Nat.lt_of_mul_lt_mul_right (a := Q) ?_
      nlinarith [Nat.mul_le_mul_right t h₁, Nat.mul_le_mul_right (2^30) (Nat.succ_le_of_lt h₄)]
    omega

end LonelyRunner.Gain55
