module

public import Gain55.LatticeMixedSizeEval

@[expose] public section

/-!
The meaning of the evaluation in `LatticeMixedSizeEval`: if `sizeRange` is true, then the signed
sum of the quadratic forms over the divisors of 30 is at most the goal of (20b), for each column.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-- The number of multiples of d in the cell t, that is in (qt/45576, q(t+1)/45576]. -/
def sizeCount (q d t : ℕ) : ℕ := q*(t+1)/(45576*d) - q*t/(45576*d)

/-- The quadratic form of one block for the column k, at the vector x. -/
def sizeBlockSum (p : SizeBlock) (x : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ u ∈ range p.rows.length, ∑ t ∈ range p.len,
    sizeDigit (p.rows.getD u 0) t k*x (p.i+u)*x (p.j+t)

/-- The size of a block, so that no lane overflows. -/
def SizeBlock.Fits (p : SizeBlock) : Prop :=
  p.i+p.rows.length ≤ 432 ∧ p.j+p.len ≤ 432 ∧ 0 < p.len ∧ p.len ≤ 150 ∧ p.rows.length ≤ 8

instance (p : SizeBlock) : Decidable p.Fits := by unfold SizeBlock.Fits; infer_instance

private theorem digit_le (R t k : ℕ) : sizeDigit R t k ≤ 65535 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))

private theorem tag_div (A P n : ℕ) (hP : P < 2^64) : (A*2^64+P)/2^(64+n) = A/2^n := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, mul_comm A, Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt hP, add_zero]

theorem sizeBlockRaw_eq {p : SizeBlock} (hp : p.Fits) {x : ℕ → ℕ} (hx : ∀ t, x t ≤ 10) {P : ℕ}
    (hP : P < 2^64) : sizeBlockRaw p (sizeLanes 44 x 432*2^64+P) (sizeLanes 210 x 432*2^64+P) =
      sizeLanes 42 (sizeBlockSum p x) 5 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hp
  set w : ℕ → ℕ → ℕ := fun u t => sizeLanes 42 (sizeDigit (p.rows.getD u 0) t) 5 with hw
  set v : ℕ → ℕ := fun t => ∑ u ∈ range p.rows.length, x (p.i+u)*w u t with hv
  have hX : sizeRowSum p.len p.rows p.i (sizeLanes 44 x 432*2^64+P) =
      ∑ t ∈ range p.len, v t*2^(210*(p.len-(t+1))) := by
    simp only [hv, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    have hd : (2:ℕ)^14 ∣ 2^44 := pow_dvd_pow 2 (by norm_num)
    rw [tag_div _ _ _ hP, ← Nat.mod_mod_of_dvd _ hd, sizeLanes_get (by omega) fun t _ =>
      (hx t).trans_lt (by norm_num), Nat.mod_eq_of_lt ((hx _).trans_lt (by norm_num)), sizeRow_eq,
      mul_sum]
    exact sum_congr rfl fun t _ => by rw [← mul_assoc]
  have hY : (sizeLanes 210 x 432*2^64+P)/2^(64+210*p.j) % 2^(210*p.len) =
      sizeLanes 210 (fun t => x (p.j+t)) p.len := by
    rw [tag_div _ _ _ hP, sizeLanes_block h₂ fun t _ => (hx t).trans_lt (by norm_num)]
  have hw' (u t : ℕ) : w u t ≤ sizeLanes 42 (fun _ => 65535) 5 :=
    sum_le_sum fun k _ => Nat.mul_le_mul_right _ (digit_le _ _ _)
  have hv' (t : ℕ) : v t ≤ 80*sizeLanes 42 (fun _ => 65535) 5 := by
    refine (sum_le_sum fun u _ => Nat.mul_le_mul (hx _) (hw' u t)).trans ?_
    rw [sum_const, card_range, smul_eq_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hV : ∑ t ∈ range p.len, v t ≤ 12000*sizeLanes 42 (fun _ => 65535) 5 := by
    refine (sum_le_sum fun t _ => hv' t).trans ?_
    rw [sum_const, card_range, smul_eq_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hY' : ∑ t ∈ range p.len, x (p.j+t) ≤ 1500 := by
    refine (sum_le_sum fun t _ => hx _).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
    omega
  rw [sizeBlockRaw, hX, hY, sizeLanes_dot h₃ ((Nat.mul_le_mul hV hY').trans_lt (by
    norm_num [sizeLanes, sum_range_succ]))]
  simp only [hv, hw, sum_mul]
  rw [sum_comm, ← sum_product']
  simp only [mul_right_comm (x _) (sizeLanes _ _ _)]
  rw [sizeLanes_sum]
  refine sizeLanes_congr fun k _ => ?_
  rw [sum_product, sizeBlockSum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun t _ => by ring

theorem sizeBlockSum_le {p : SizeBlock} (hp : p.Fits) {x : ℕ → ℕ} (hx : ∀ t, x t ≤ 10) (k : ℕ) :
    sizeBlockSum p x k ≤ 7864200000 := by
  obtain ⟨_,_,_,h₄,h₅⟩ := hp
  calc sizeBlockSum p x k ≤ ∑ u ∈ range p.rows.length, ∑ t ∈ range p.len, 65535*10*10 :=
        sum_le_sum fun u _ => sum_le_sum fun t _ =>
          Nat.mul_le_mul (Nat.mul_le_mul (digit_le _ _ _) (hx _)) (hx _)
    _ = p.rows.length*p.len*6553500 := by simp only [sum_const, card_range, smul_eq_mul]; ring
    _ ≤ 8*150*6553500 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h₅ h₄)
    _ = _ := by norm_num

/-! ### The whole table -/

/-- The quadratic form of the table for the column k. -/
def sizeTotal (l : List SizeBlock) (x : ℕ → ℕ) (k : ℕ) : ℕ :=
  (l.map fun p => sizeBlockSum p x k).sum

/-- The conditions on the table under which the evaluation is exact. -/
def SizeFits (l : List SizeBlock) : Prop := l.length ≤ 100 ∧ ∀ p ∈ l, p.Fits

instance (l : List SizeBlock) : Decidable (SizeFits l) := by unfold SizeFits; infer_instance

private theorem lanes_add (s : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    sizeLanes s f n + sizeLanes s g n = sizeLanes s (fun t => f t+g t) n := by
  unfold sizeLanes
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _ => (add_mul _ _ _).symm

private theorem total_eq {l : List SizeBlock} (hl : ∀ p ∈ l, p.Fits) {x : ℕ → ℕ}
    (hx : ∀ t, x t ≤ 10) {P : ℕ} (hP : P < 2^64) :
    (l.map fun p => sizeBlockRaw p (sizeLanes 44 x 432*2^64+P) (sizeLanes 210 x 432*2^64+P)).sum =
      sizeLanes 42 (sizeTotal l x) 5 := by
  induction l with
  | nil => simp [sizeTotal, sizeLanes]
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, sizeBlockRaw_eq (hl p (by simp)) hx hP,
      ih fun p h => hl p (by simp [h]), lanes_add]
    rfl

private theorem total_le {l : List SizeBlock} (hl : SizeFits l) {x : ℕ → ℕ} (hx : ∀ t, x t ≤ 10)
    (k : ℕ) : sizeTotal l x k ≤ 786420000000 := by
  have key : ∀ l : List SizeBlock, (∀ p ∈ l, p.Fits) → sizeTotal l x k ≤ l.length*7864200000 := by
    intro l hl
    induction l with
    | nil => simp [sizeTotal]
    | cons p l ih =>
      have h₁ := sizeBlockSum_le (hl p (by simp)) hx k
      have h₂ := ih fun p h => hl p (by simp [h])
      have h₃ : sizeTotal (p :: l) x k = sizeBlockSum p x k + sizeTotal l x k := rfl
      rw [h₃, List.length_cons]
      omega
  have := key l hl.2
  have := hl.1
  omega

/-! ### The counts -/

private theorem pack_eq (c : ℕ → ℕ) (s n : ℕ) : sizePack c s n = sizeLanes s c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sizeLanes_succ, ← ih, ← Nat.shiftLeft_eq]
    rfl

private theorem const_eq (s : ℕ) (K : ℕ → ℕ → ℕ → Bool) : sizeConst s K =
    K (sizeLanes s (fun t => t) 432) (sizeLanes s (fun t => t+1) 432)
      (sizeLanes s (fun _ => 16383) 432) := by
  have h : 16383*sizeLanes s (fun _ => 1) 432 = sizeLanes s (fun _ => 16383) 432 := by
    unfold sizeLanes; rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  unfold sizeConst
  simp only [sizeForce_eq, pack_eq, Nat.add_eq, Nat.mul_eq, lanes_add, h]

theorem sizeCount_le {q d : ℕ} (hq : q ≤ 443000) (hd : 0 < d) (t : ℕ) : sizeCount q d t ≤ 10 := by
  have h₁ : q*(t+1)/(45576*d) < q*t/(45576*d)+11 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have := Nat.lt_div_mul_add (a := q*t) (b := 45576*d) (by positivity)
    nlinarith
  unfold sizeCount
  omega

private theorem vector_eq {q d s : ℕ} (hq : q ≤ 443000) (hd : 0 < d) (hd' : d ≤ 30) (hs : 44 ≤ s) :
    sizeVector (sizeLanes s (fun t => t) 432) (sizeLanes s (fun t => t+1) 432)
      (sizeLanes s (fun _ => 16383) 432) (q*2^30/(45576*d)+1) =
        sizeLanes s (sizeCount q d) 432*2^64+(q*2^30/(45576*d)+1) := by
  set P := q*2^30/(45576*d)+1 with hP
  have hP' : P ≤ 10*2^30 := by
    have : q*2^30/(45576*d) < 10*2^30 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      nlinarith
    omega
  have key (c : ℕ → ℕ) (hc : ∀ t < 432, c t ≤ 432) :
      Nat.land (Nat.shiftRight (Nat.mul P (sizeLanes s c 432)) 30)
        (sizeLanes s (fun _ => 16383) 432) = sizeLanes s (fun t => q*c t/(45576*d)) 432 := by
    have e : Nat.mul P (sizeLanes s c 432) = sizeLanes s (fun t => P*c t) 432 := by
      unfold sizeLanes
      rw [Nat.mul_eq, mul_sum]
      exact sum_congr rfl fun t _ => by ring
    rw [e]
    refine (sizeLanes_mask hs fun t ht => ?_).trans (sizeLanes_congr fun t ht => ?_)
    · exact (Nat.mul_le_mul hP' (hc t ht)).trans_lt (by norm_num)
    · refine size_floor (by positivity) ?_
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd') (hc t ht)).trans_lt (by norm_num)
  unfold sizeVector
  rw [key _ fun t ht => by omega, key _ fun t ht => by omega]
  have e := sizeLanes_sub (s := s) (n := 432) (f := fun t => q*(t+1)/(45576*d))
    (g := fun t => q*t/(45576*d)) fun t _ => Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  refine congrArg (· + P) ((Nat.shiftLeft_eq _ _).trans ?_)
  exact congrArg (·*2^64) e

/-! ### The comparison -/

/-- The entry 0 ≤ k < 5 of the goals in (20b), in units of 1e-5. -/
def sizeGoal (k : ℕ) : ℕ := [1000, 450, 160, 30, 750].getD k 0

/-- The forms of the divisors 1, 6, 10, 15 of 30. -/
def sizePlus (l : List SizeBlock) (q k : ℕ) : ℕ :=
  sizeTotal l (sizeCount q 1) k + sizeTotal l (sizeCount q 6) k +
    (sizeTotal l (sizeCount q 10) k + sizeTotal l (sizeCount q 15) k)

/-- The forms of the divisors 2, 3, 5, 30 of 30. -/
def sizeMinus (l : List SizeBlock) (q k : ℕ) : ℕ :=
  sizeTotal l (sizeCount q 2) k + sizeTotal l (sizeCount q 3) k +
    (sizeTotal l (sizeCount q 5) k + sizeTotal l (sizeCount q 30) k)

private theorem le_eq {f g : ℕ → ℕ} (hf : ∀ k < 5, f k < 2^42) (hg : ∀ k < 5, g k < 2^42)
    {q k e : ℕ} (hk : k < 5) (h : sizeLe (sizeLanes 42 f 5) (sizeLanes 42 g 5) q k e = true) :
    44521*f k ≤ 44521*g k + q*(e*q+1055000) := by
  have key {f : ℕ → ℕ} (hf : ∀ k < 5, f k < 2^42) :
      Nat.land (Nat.shiftRight (sizeLanes 42 f 5) (Nat.mul 42 k)) 4398046511103 = f k := by
    have h₁ : Nat.land (Nat.shiftRight (sizeLanes 42 f 5) (Nat.mul 42 k)) 4398046511103 =
        Nat.shiftRight (sizeLanes 42 f 5) (42*k) % 2^42 :=
      Nat.and_two_pow_sub_one_eq_mod _ 42
    rw [h₁, ← sizeLanes_get hk hf]
    exact congrArg (· % 2^42) (Nat.shiftRight_eq_div_pow _ _)
  rw [sizeLe, key hf, key hg] at h
  exact Nat.le_of_ble_eq_true h

theorem sizeRange_sound {l : List SizeBlock} (hl : SizeFits l) {m₀ n : ℕ}
    (h : sizeRange l m₀ n = true) (hn : m₀+n ≤ 2216) {m : ℕ} (h₁ : m₀ ≤ m) (h₂ : m < m₀+n) :
    ∀ k < 5, 44521*sizePlus l (200*m) k ≤
      44521*sizeMinus l (200*m) k + 200*m*(sizeGoal k*(200*m)+1055000) := by
  rw [sizeRange, const_eq, const_eq, sizeForm_eq] at h
  have hq : 200*m ≤ 443000 := by omega
  have ht : sizeTest (sizeLanes 44 (fun t => t) 432) (sizeLanes 44 (fun t => t+1) 432)
      (sizeLanes 44 (fun _ => 16383) 432) (sizeLanes 210 (fun t => t) 432)
      (sizeLanes 210 (fun t => t+1) 432) (sizeLanes 210 (fun _ => 16383) 432)
      (fun C C' => (l.map fun p => sizeBlockRaw p C C').sum + 0) m = true := by
    clear hn hq
    induction n with
    | zero => omega
    | succ n ih =>
      dsimp only at h ih
      rw [sizeAnd_eq, Bool.and_eq_true] at h
      rcases (Nat.lt_succ_iff_lt_or_eq.mp (show m < (m₀+n)+1 by omega)) with h₃|h₃
      · exact ih h.2 h₃
      · rw [h₃]; exact h.1
  have hv {d : ℕ} (hd : 0 < d) (hd' : d ≤ 30) :
      sizeValue (sizeLanes 44 (fun t => t) 432) (sizeLanes 44 (fun t => t+1) 432)
        (sizeLanes 44 (fun _ => 16383) 432) (sizeLanes 210 (fun t => t) 432)
        (sizeLanes 210 (fun t => t+1) 432) (sizeLanes 210 (fun _ => 16383) 432) (200*m)
        (fun C C' => (l.map fun p => sizeBlockRaw p C C').sum + 0) d =
          sizeLanes 42 (sizeTotal l (sizeCount (200*m) d)) 5 := by
    have e : Nat.succ (Nat.div (Nat.mul (200*m) 1073741824) (Nat.mul 45576 d)) =
        200*m*2^30/(45576*d)+1 := by
      rw [show (2:ℕ)^30 = 1073741824 by norm_num]; rfl
    have hP : 200*m*2^30/(45576*d)+1 < 2^64 := by
      have := Nat.div_le_self (200*m*2^30) (45576*d)
      omega
    unfold sizeValue
    simp only [mixForce_eq, e]
    rw [vector_eq hq hd hd' (by norm_num), vector_eq hq hd hd' (by norm_num), add_zero]
    exact total_eq hl.2 (sizeCount_le hq hd) hP
  have hb {d : ℕ} (hd : 0 < d) (k : ℕ) := total_le hl (sizeCount_le hq hd) k
  have hf : ∀ k < 5, sizePlus l (200*m) k < 2^42 := fun k _ => by
    have h₁ := hb (d := 1) (by norm_num) k
    have h₂ := hb (d := 6) (by norm_num) k
    have h₃ := hb (d := 10) (by norm_num) k
    have h₄ := hb (d := 15) (by norm_num) k
    unfold sizePlus; omega
  have hg : ∀ k < 5, sizeMinus l (200*m) k < 2^42 := fun k _ => by
    have h₁ := hb (d := 2) (by norm_num) k
    have h₂ := hb (d := 3) (by norm_num) k
    have h₃ := hb (d := 5) (by norm_num) k
    have h₄ := hb (d := 30) (by norm_num) k
    unfold sizeMinus; omega
  unfold sizeTest at ht
  simp only [sizeForce_eq, sizeAnd_eq, Bool.and_eq_true, Nat.mul_eq] at ht
  rw [hv (by norm_num) (by norm_num), hv (by norm_num) (by norm_num),
    hv (by norm_num) (by norm_num), hv (by norm_num) (by norm_num),
    hv (by norm_num) (by norm_num), hv (by norm_num) (by norm_num),
    hv (by norm_num) (by norm_num), hv (by norm_num) (by norm_num)] at ht
  simp only [Nat.add_eq, lanes_add] at ht
  obtain ⟨t₀,t₁,t₂,t₃,t₄⟩ := ht
  intro k hk
  interval_cases k
  · exact le_eq hf hg hk t₀
  · exact le_eq hf hg hk t₁
  · exact le_eq hf hg hk t₂
  · exact le_eq hf hg hk t₃
  · exact le_eq hf hg hk t₄

end LonelyRunner.Gain55
