module

public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! # Difference bounds packed in one natural number

A table of 36 bounds, of 16 bits each, is stored in a single natural number. The kernel then
updates a whole table with about ten operations on natural numbers. This file proves that the
packed operations act on the entries as intended. -/

@[expose] public section

namespace Paper2

/-- The number with the base-`2 ^ 16` digits `d 0, …, d (n - 1)`. -/
def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, d => pack n d + 2 ^ (16 * n) * d n

/-! ### The packed operations -/

/-- The digits `2 ^ 15`. -/
def maskH : ℕ := 123667087746558165439758092756111987839645747270138240181643674708965534024427194986448887311738950152119272103268434483434279841980065974642809985662300073644485705497346048
/-- The digits `1`. -/
def ones : ℕ := 3774020011796819013664492576785644160145439064640449224293325033842942322522802581373562234855314640872780520729627517194649653380739318073816222706979372364638845992961
/-- The digit `2 ^ 16 - 1` at the start of each row. -/
def maskC : ℕ := 204583791244958550883592974457077364323315091474725591264550355158062752984236945937600965146131401666220689789582732883828968880476553661062630670335
/-- The digit `1` in each column of the first row. -/
def rowOnes : ℕ := 1208944266640182156001281
/-- The digit `1` at the start of each row. -/
def colOnes : ℕ := 3121748550315992231381597229832568311944992621877250190959797896666861264732386449036407494409573535762885325239684640021804667436889504250593281

/-- The minimum of corresponding digits below `2 ^ 15`. -/
def fmin (x y : ℕ) : ℕ :=
  (fun m => Nat.xor x (Nat.land (Nat.xor x y) (Nat.sub m (Nat.shiftRight m 15))))
    (Nat.land (Nat.sub (Nat.add x maskH) y) maskH)

/-- The digit in row `u` and column `v`. -/
def get (D u v : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight D (Nat.add (Nat.mul 96 u) (Nat.mul 16 v))) 65535

/-- The new table when the difference of the entries `a` and `b` is at most `c - B`. All entries
are stored with the bias `B`. -/
def tight (B D a b c : ℕ) : ℕ :=
  fmin D (Nat.sub (Nat.add (Nat.add
    (Nat.mul (Nat.land (Nat.shiftRight D (Nat.mul 16 a)) maskC) rowOnes)
    (Nat.mul (Nat.land (Nat.shiftRight D (Nat.mul 96 b)) 79228162514264337593543950335) colOnes))
    (Nat.mul c ones)) (Nat.mul (Nat.mul 2 B) ones))

/-! ### Digits -/

theorem pack_congr {n : ℕ} {d e : ℕ → ℕ} (h : ∀ i < n, d i = e i) : pack n d = pack n e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, pack, ih fun i hi => h i (by omega), h n (by omega)]

theorem pack_lt {n : ℕ} {d : ℕ → ℕ} (h : ∀ i < n, d i < 2 ^ 16) : pack n d < 2 ^ (16 * n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h n (by omega)
    rw [pack, show 16 * (n + 1) = 16 * n + 16 by ring, pow_add]
    calc _ < 2 ^ (16 * n) + 2 ^ (16 * n) * d n := by omega
      _ = 2 ^ (16 * n) * (d n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2

theorem testBit_pack {n : ℕ} {d : ℕ → ℕ} (h : ∀ i < n, d i < 2 ^ 16) (j : ℕ) :
    (pack n d).testBit j = (decide (j / 16 < n) && (d (j / 16)).testBit (j % 16)) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h1 := pack_lt fun i (hi : i < n) => h i (by omega)
    rw [pack, add_comm, Nat.testBit_two_pow_mul_add _ h1]
    split_ifs with hj
    · rw [ih fun i hi => h i (by omega)]
      congr 1
      simp only [decide_eq_decide]; omega
    · rcases Nat.lt_or_ge j (16 * n + 16) with h2 | h2
      · rw [show j / 16 = n by omega, show j - 16 * n = j % 16 by omega]; simp
      · have h3 : ¬j / 16 < n + 1 := by omega
        simp only [h3, decide_false, Bool.false_and]
        exact Nat.testBit_lt_two_pow ((h n (by omega)).trans_le
          (Nat.pow_le_pow_right (by norm_num) (by omega)))

section
variable {n : ℕ} {d e : ℕ → ℕ}

theorem land_pack (hd : ∀ i < n, d i < 2 ^ 16) (he : ∀ i < n, e i < 2 ^ 16) :
    Nat.land (pack n d) (pack n e) = pack n fun i => d i &&& e i := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  change (pack n d &&& pack n e).testBit j = _
  rw [Nat.testBit_and, testBit_pack hd, testBit_pack he, testBit_pack fun i hi =>
    Nat.and_lt_two_pow _ (he i hi), Nat.testBit_and]
  cases decide (j / 16 < n) <;> simp

theorem xor_pack (hd : ∀ i < n, d i < 2 ^ 16) (he : ∀ i < n, e i < 2 ^ 16) :
    Nat.xor (pack n d) (pack n e) = pack n fun i => d i ^^^ e i := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  change (pack n d ^^^ pack n e).testBit j = _
  rw [Nat.testBit_xor, testBit_pack hd, testBit_pack he, testBit_pack fun i hi =>
    Nat.xor_lt_two_pow (hd i hi) (he i hi), Nat.testBit_xor]
  cases decide (j / 16 < n) <;> simp

theorem add_pack : pack n d + pack n e = pack n fun i => d i + e i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, pack, pack, ← ih]; ring

theorem sub_pack (h : ∀ i < n, e i ≤ d i) : pack n d - pack n e = pack n fun i => d i - e i := by
  have : pack n (fun i => d i - e i) + pack n e = pack n d := by
    rw [add_pack]; exact pack_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem mul_pack (c : ℕ) : c * pack n d = pack n fun i => c * d i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, pack, ← ih]; ring

end

theorem maskH_eq : maskH = pack 36 fun _ => 2 ^ 15 := by decide +kernel
theorem ones_eq : ones = pack 36 fun _ => 1 := by decide +kernel
theorem maskC_eq : maskC = pack 36 fun i => if i % 6 = 0 then 65535 else 0 := by decide +kernel
theorem rowOnes_eq : rowOnes = pack 6 fun _ => 1 := by decide +kernel
theorem colOnes_eq : colOnes = pack 36 fun i => if i % 6 = 0 then 1 else 0 := by decide +kernel
theorem rowMask_eq : 79228162514264337593543950335 = pack 6 fun _ => 65535 := by decide +kernel

theorem and_two_pow_15 {s : ℕ} (hs : s < 2 ^ 16) :
    s &&& 2 ^ 15 = (if 2 ^ 15 ≤ s then 1 else 0) * 2 ^ 15 := by
  rw [Nat.and_two_pow]
  congr 1
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with h
  · rw [show s / 2 ^ 15 = 1 by omega]; rfl
  · rw [show s / 2 ^ 15 = 0 by omega]; rfl

/-- `fmin` takes the minimum of each digit. -/
theorem fmin_pack {d e : ℕ → ℕ} (hd : ∀ i < 36, d i < 2 ^ 15) (he : ∀ i < 36, e i < 2 ^ 15) :
    fmin (pack 36 d) (pack 36 e) = pack 36 fun i => min (d i) (e i) := by
  have hd' : ∀ i < 36, d i < 2 ^ 16 := fun i hi => (hd i hi).trans (by norm_num)
  have he' : ∀ i < 36, e i < 2 ^ 16 := fun i hi => (he i hi).trans (by norm_num)
  have h1 : Nat.land (Nat.sub (Nat.add (pack 36 d) maskH) (pack 36 e)) maskH
      = 2 ^ 15 * pack 36 fun i => if e i ≤ d i then 1 else 0 := by
    change Nat.land (pack 36 d + maskH - pack 36 e) maskH = _
    rw [maskH_eq, add_pack, sub_pack fun i hi => by have := he i hi; omega,
      land_pack (fun i hi => by have := hd i hi; omega) (fun i hi => by norm_num), mul_pack]
    refine pack_congr fun i hi => ?_
    have h2 := hd i hi; have h3 := he i hi
    rw [and_two_pow_15 (by omega), mul_comm]
    exact congrArg _ (if_congr (by omega) rfl rfl)
  have h2 : ∀ b : ℕ, Nat.sub (2 ^ 15 * b) (Nat.shiftRight (2 ^ 15 * b) 15) = 32767 * b := by
    intro b
    change 2 ^ 15 * b - (2 ^ 15 * b) >>> 15 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity)]; omega
  unfold fmin
  simp only [h1, h2]
  rw [mul_pack, xor_pack hd' he', land_pack (fun i hi => Nat.xor_lt_two_pow (hd' i hi) (he' i hi))
    (fun i hi => by split_ifs <;> norm_num), xor_pack hd' (fun i hi => ?_)]
  · refine pack_congr fun i hi => ?_
    split_ifs with h
    · rw [min_eq_right h, mul_one, show (32767 : ℕ) = 2 ^ 15 - 1 by norm_num,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (hd i hi) (he i hi)),
        ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · rw [min_eq_left (by omega), mul_zero, Nat.and_zero, Nat.xor_zero]
  · refine Nat.and_lt_two_pow _ ?_
    split_ifs <;> norm_num

theorem shift_land {d e : ℕ → ℕ} {a n : ℕ} (hd : ∀ i < 36, d i < 2 ^ 16)
    (he : ∀ i < n, e i < 2 ^ 16) (h : ∀ i < n, 36 ≤ i + a → e i = 0) :
    Nat.land (Nat.shiftRight (pack 36 d) (16 * a)) (pack n e)
      = pack n fun i => d (i + a) &&& e i := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  change ((pack 36 d) >>> (16 * a) &&& pack n e).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_pack hd, testBit_pack he,
    testBit_pack fun i hi => Nat.and_lt_two_pow _ (he i hi), Nat.testBit_and,
    show (16 * a + j) / 16 = j / 16 + a by omega, show (16 * a + j) % 16 = j % 16 by omega]
  by_cases h1 : j / 16 < n
  · by_cases h2 : j / 16 + a < 36
    · simp [h1, h2]
    · simp [h1, h2, h _ h1 (by omega)]
  · simp [h1]

theorem get_pack {d : ℕ → ℕ} (hd : ∀ i < 36, d i < 2 ^ 16) {u v : ℕ} (hu : u < 6) (hv : v < 6) :
    get (pack 36 d) u v = d (6 * u + v) := by
  have h := shift_land (e := fun _ => 65535) (a := 6 * u + v) (n := 1) hd
    (fun i _ => by norm_num) (fun i hi h => by omega)
  unfold get
  have e1 : Nat.add (Nat.mul 96 u) (Nat.mul 16 v) = 16 * (6 * u + v) := by
    change 96 * u + 16 * v = _; ring
  have e2 : 65535 = pack 1 fun _ => 65535 := rfl
  rw [e1]
  refine h.trans ?_
  have h2 := hd (6 * u + v) (by omega)
  simp only [pack, mul_zero, pow_zero, one_mul, zero_add]
  rw [show (65535 : ℕ) = 2 ^ 16 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt h2]

set_option exponentiation.threshold 600 in
theorem spread_col (r : ℕ → ℕ) : (pack 36 fun i => if i % 6 = 0 then r (i / 6) else 0) * rowOnes
    = pack 36 fun i => r (i / 6) := by
  rw [rowOnes_eq]; simp [pack]; ring

set_option exponentiation.threshold 600 in
theorem spread_row (r : ℕ → ℕ) : pack 6 r * colOnes = pack 36 fun i => r (i % 6) := by
  rw [colOnes_eq]; simp [pack]; ring

/-- `tight` performs the update of every digit. -/
theorem tight_pack {d : ℕ → ℕ} {B a b c : ℕ} (ha : a < 6) (hb : b < 6)
    (hd : ∀ i < 36, d i ≤ 2 * B) (hB : 4 * B + c < 2 ^ 15)
    (h : ∀ i < 36, 2 * B ≤ d (6 * (i / 6) + a) + d (6 * b + i % 6) + c) :
    tight B (pack 36 d) a b c = pack 36 fun i =>
      min (d i) (d (6 * (i / 6) + a) + d (6 * b + i % 6) + c - 2 * B) := by
  have hd' : ∀ i < 36, d i < 2 ^ 16 := fun i hi => by have := hd i hi; omega
  have h1 : Nat.mul (Nat.land (Nat.shiftRight (pack 36 d) (Nat.mul 16 a)) maskC) rowOnes
      = pack 36 fun i => d (6 * (i / 6) + a) := by
    change Nat.land (Nat.shiftRight (pack 36 d) (16 * a)) maskC * rowOnes = _
    rw [maskC_eq, shift_land hd' (fun i _ => by split_ifs <;> norm_num)
      (fun i hi h => ite_eq_right (by omega)), ← spread_col fun u => d (6 * u + a)]
    refine congrArg (· * rowOnes) (pack_congr fun i hi => ?_)
    split_ifs with h2
    · rw [show (65535 : ℕ) = 2 ^ 16 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (hd' _ (by omega)), show i + a = 6 * (i / 6) + a by omega]
    · exact Nat.and_zero _
  have h2 : Nat.mul (Nat.land (Nat.shiftRight (pack 36 d) (Nat.mul 96 b))
      79228162514264337593543950335) colOnes = pack 36 fun i => d (6 * b + i % 6) := by
    have e1 : Nat.mul 96 b = 16 * (6 * b) := by change 96 * b = _; ring
    change Nat.land (Nat.shiftRight (pack 36 d) (Nat.mul 96 b)) _ * colOnes = _
    rw [e1, rowMask_eq, shift_land hd' (fun i _ => by norm_num)
      (fun i hi h => by omega), ← spread_row fun v => d (6 * b + v)]
    refine congrArg (· * colOnes) (pack_congr fun i hi => ?_)
    rw [show (65535 : ℕ) = 2 ^ 16 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (hd' _ (by omega)), add_comm]
  have h3 : ∀ x : ℕ, Nat.mul x ones = pack 36 fun _ => x := fun x => by
    change x * ones = _
    rw [ones_eq, mul_pack]; simp
  unfold tight
  rw [h1, h2, h3, h3, show Nat.mul 2 B = 2 * B from rfl]
  change fmin _ (pack 36 _ + pack 36 _ + pack 36 _ - pack 36 _) = _
  rw [add_pack, add_pack, sub_pack h, fmin_pack]
  · intro i hi; have := hd i hi; omega
  · intro i hi
    have h4 := hd (6 * (i / 6) + a) (by omega)
    have h5 := hd (6 * b + i % 6) (by omega)
    omega

end Paper2
