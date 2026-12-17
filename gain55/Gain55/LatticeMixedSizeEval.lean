module

public import Gain55.LatticeMixedSizeLanes

@[expose] public section

/-!
A kernel evaluation of the quadratic forms for the finite sizes of (20b). The mesh has 432 cells of
length 1/216 in each coordinate, and the table gives for each pair of cells one entry for each of
the five columns. For a divisor d the vector of the form counts the multiples of d in a cell at the
scale N = q/211. Five values of 42 bits are packed in a lane of 210 bits, and each block of rows
needs one product of two long numbers. All literals are evaluated before they are used.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-! ### Definitions -/

/-- Consecutive rows i, i+1, … of the table, with the cells j ≤ t < j+len. An entry has 80 bits, 16
for each of the five columns, and the first cell is in the lowest bits. -/
structure SizeBlock where
  (i j len : ℕ)
  rows : List ℕ

/-- f n, where the kernel evaluates n first. -/
def sizeForce (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun k _ => f (Nat.succ k)) n

def sizeAnd (b c : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false c b

/-- The five fields of 16 bits moved to lanes of 42 bits. -/
def sizeSpread (x : ℕ) : ℕ :=
  Nat.add (Nat.land x 65535) (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight x 16) 65535) 42)
    (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight x 32) 65535) 84)
    (Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight x 48) 65535) 126)
      (Nat.shiftLeft (Nat.land (Nat.shiftRight x 64) 65535) 168))))

/-- A row of L entries in lanes of 210 bits, in reversed order. -/
def sizeRow (L R : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun t ih => Nat.add ih
    (mixForce (Nat.land (Nat.shiftRight R (Nat.mul 80 t)) 1208925819614629174706175) fun x =>
      Nat.shiftLeft (sizeSpread x) (Nat.mul 210 (Nat.sub L (Nat.succ t))))) L

/-- The sum of the rows from row i on, weighted by the lanes of 44 bits of the argument, plus F. -/
def sizeRows (L : ℕ) (K : (ℕ → ℕ) → Bool) (l : List ℕ) : ℕ → (ℕ → ℕ) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → ℕ) → Bool) (fun _ F => K F)
    (fun R _ ih i F => sizeForce (Nat.add 64 (Nat.mul 44 i)) fun s =>
      sizeForce (sizeRow L R) fun r => sizeForce (Nat.succ i) fun i' => ih i' fun C =>
        Nat.add (Nat.mul (Nat.land (Nat.shiftRight C s) 16383) r) (F C)) l

/-- The quadratic form of the table l, as a function of the two packed vectors. -/
def sizeForm (K : (ℕ → ℕ → ℕ) → Bool) (l : List SizeBlock) : (ℕ → ℕ → ℕ) → Bool :=
  List.rec (motive := fun _ => (ℕ → ℕ → ℕ) → Bool) (fun F => K F)
    (fun p _ ih F => sizeRows p.len (fun G =>
      sizeForce (Nat.add 64 (Nat.mul 210 p.j)) fun s =>
      sizeForce (Nat.pred (Nat.pow 2 (Nat.mul 210 p.len))) fun M =>
      sizeForce (Nat.mul 210 (Nat.pred p.len)) fun t =>
      ih fun C C' => Nat.add (Nat.land (Nat.shiftRight (Nat.mul (G C)
        (Nat.land (Nat.shiftRight C' s) M)) t)
          1645504557321206042154969182557350504982735865633579863348609023) (F C C'))
      p.rows p.i fun _ => 0) l

/-- The packed counts. The lowest 64 bits hold P, so that literals for different sizes differ. -/
def sizeVector (I J M P : ℕ) : ℕ :=
  Nat.add (Nat.shiftLeft (Nat.sub (Nat.land (Nat.shiftRight (Nat.mul P J) 30) M)
    (Nat.land (Nat.shiftRight (Nat.mul P I) 30) M)) 64) P

/-- The value of the form F for the divisor d. -/
def sizeValue (I J M I' J' M' q : ℕ) (F : ℕ → ℕ → ℕ) (d : ℕ) : ℕ :=
  mixForce (Nat.succ (Nat.div (Nat.mul q 1073741824) (Nat.mul 45576 d))) fun P =>
  mixForce (sizeVector I J M P) fun C => mixForce (sizeVector I' J' M' P) fun C' => F C C'

/-- The comparison for the column k with the goal e. -/
def sizeLe (P Q q k e : ℕ) : Bool :=
  Nat.ble (Nat.mul 44521 (Nat.land (Nat.shiftRight P (Nat.mul 42 k)) 4398046511103))
    (Nat.add (Nat.mul 44521 (Nat.land (Nat.shiftRight Q (Nat.mul 42 k)) 4398046511103))
      (Nat.mul q (Nat.add (Nat.mul e q) 1055000)))

/-- The comparison of all five columns at the size m. -/
def sizeTest (I J M I' J' M' : ℕ) (F : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  sizeForce (Nat.mul 200 m) fun q =>
  sizeForce (Nat.add
    (Nat.add (sizeValue I J M I' J' M' q F 1) (sizeValue I J M I' J' M' q F 6))
    (Nat.add (sizeValue I J M I' J' M' q F 10) (sizeValue I J M I' J' M' q F 15))) fun P =>
  sizeForce (Nat.add
    (Nat.add (sizeValue I J M I' J' M' q F 2) (sizeValue I J M I' J' M' q F 3))
    (Nat.add (sizeValue I J M I' J' M' q F 5) (sizeValue I J M I' J' M' q F 30))) fun Q =>
  sizeAnd (sizeLe P Q q 0 1000) (sizeAnd (sizeLe P Q q 1 450) (sizeAnd (sizeLe P Q q 2 160)
    (sizeAnd (sizeLe P Q q 3 30) (sizeLe P Q q 4 750))))

/-- The number with the entry c t in lane t < n. -/
def sizePack (c : ℕ → ℕ) (s n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun t ih => Nat.add ih (Nat.shiftLeft (c t) (Nat.mul s t))) n

/-- The packed vectors t, t+1 and 16383 for t < 432. -/
def sizeConst (s : ℕ) (K : ℕ → ℕ → ℕ → Bool) : Bool :=
  sizeForce (sizePack (fun _ => 1) s 432) fun O => sizeForce (sizePack (fun t => t) s 432) fun I =>
  sizeForce (Nat.add I O) fun J => sizeForce (Nat.mul 16383 O) fun M => K I J M

/-- The comparison for the k sizes from m₀ on. -/
def sizeRange (l : List SizeBlock) (m₀ k : ℕ) : Bool :=
  sizeConst 44 fun I J M => sizeConst 210 fun I' J' M' =>
  sizeForm (fun F => Nat.rec (motive := fun _ => Bool) true (fun t ih =>
    sizeAnd (sizeTest I J M I' J' M' F (Nat.add m₀ t)) ih) k) l (fun _ _ => 0)

/-! ### Meaning of the evaluation -/

theorem sizeForce_eq (n : ℕ) (f : ℕ → Bool) : sizeForce n f = f n := by cases n <;> rfl

theorem sizeAnd_eq (b c : Bool) : sizeAnd b c = (b && c) := by cases b <;> rfl

private theorem land_mask (x n : ℕ) {M : ℕ} (h : M = 2^n-1) : Nat.land x M = x % 2^n := by
  subst h; exact Nat.and_two_pow_sub_one_eq_mod x n

private theorem shift_right (x n : ℕ) : Nat.shiftRight x n = x/2^n := Nat.shiftRight_eq_div_pow x n

private theorem shift_left (x n : ℕ) : Nat.shiftLeft x n = x*2^n := Nat.shiftLeft_eq x n

/-- The field k of the entry t in the row R. -/
def sizeDigit (R t k : ℕ) : ℕ := R/2^(80*t) % 2^80/2^(16*k) % 65536

theorem sizeSpread_eq (x : ℕ) :
    sizeSpread x = sizeLanes 42 (fun k => x/2^(16*k) % 65536) 5 := by
  have h (y : ℕ) : Nat.land y 65535 = y % 65536 := land_mask y 16 (by norm_num)
  have e : sizeSpread x = x % 65536 + (x/2^16 % 65536*2^42 + (x/2^32 % 65536*2^84 +
      (x/2^48 % 65536*2^126 + x/2^64 % 65536*2^168))) := by
    simp only [← h, ← shift_left, ← shift_right]
    rfl
  rw [e, sizeLanes]
  simp only [sum_range_succ, range_zero, sum_empty, mul_zero, pow_zero, Nat.div_one, mul_one,
    zero_add, Nat.reduceMul, add_assoc]

theorem sizeRow_eq (L R : ℕ) : sizeRow L R =
    ∑ t ∈ range L, sizeLanes 42 (sizeDigit R t) 5*2^(210*(L-(t+1))) := by
  have key (n : ℕ) : Nat.rec (motive := fun _ => ℕ) 0 (fun t ih => Nat.add ih
      (mixForce (Nat.land (Nat.shiftRight R (Nat.mul 80 t)) 1208925819614629174706175) fun x =>
        Nat.shiftLeft (sizeSpread x) (Nat.mul 210 (Nat.sub L (Nat.succ t))))) n =
      ∑ t ∈ range n, sizeLanes 42 (sizeDigit R t) 5*2^(210*(L-(t+1))) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum_range_succ, ← ih]
      dsimp only
      rw [mixForce_eq, land_mask _ 80 (by norm_num), shift_right, sizeSpread_eq, shift_left]
      rfl
  exact key L

/-- The weighted sum of the rows. -/
def sizeRowSum (L : ℕ) (l : List ℕ) (i C : ℕ) : ℕ :=
  ∑ u ∈ range l.length, (C/2^(64+44*(i+u)) % 2^14)*sizeRow L (l.getD u 0)

theorem sizeRows_eq (L : ℕ) (K : (ℕ → ℕ) → Bool) (l : List ℕ) (i : ℕ) (F : ℕ → ℕ) :
    sizeRows L K l i F = K fun C => sizeRowSum L l i C + F C := by
  induction l generalizing i F with
  | nil => simp [sizeRows, sizeRowSum]
  | cons R l ih =>
    have h : sizeRows L K (R :: l) i F = sizeForce (Nat.add 64 (Nat.mul 44 i)) fun s =>
        sizeForce (sizeRow L R) fun r => sizeForce (Nat.succ i) fun i' => sizeRows L K l i' fun C =>
          Nat.add (Nat.mul (Nat.land (Nat.shiftRight C s) 16383) r) (F C) := rfl
    rw [h]
    simp only [sizeForce_eq]
    rw [ih]
    congr 1
    funext C
    unfold sizeRowSum
    rw [land_mask _ 14 (by norm_num), shift_right, List.length_cons, sum_range_succ', add_assoc]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, Nat.succ_eq_add_one, add_assoc,
      add_comm 1]
    rfl

/-- The value of a block before its lanes are read. -/
def sizeBlockRaw (p : SizeBlock) (C C' : ℕ) : ℕ :=
  sizeRowSum p.len p.rows p.i C*(C'/2^(64+210*p.j) % 2^(210*p.len))/2^(210*(p.len-1)) % 2^210

theorem sizeForm_eq (K : (ℕ → ℕ → ℕ) → Bool) (l : List SizeBlock) (F : ℕ → ℕ → ℕ) :
    sizeForm K l F = K fun C C' => (l.map fun p => sizeBlockRaw p C C').sum + F C C' := by
  induction l generalizing F with
  | nil => simp [sizeForm]
  | cons p l ih =>
    have h : sizeForm K (p :: l) F = sizeRows p.len (fun G =>
        sizeForce (Nat.add 64 (Nat.mul 210 p.j)) fun s =>
        sizeForce (Nat.pred (Nat.pow 2 (Nat.mul 210 p.len))) fun M =>
        sizeForce (Nat.mul 210 (Nat.pred p.len)) fun t =>
        sizeForm K l fun C C' => Nat.add (Nat.land (Nat.shiftRight (Nat.mul (G C)
          (Nat.land (Nat.shiftRight C' s) M)) t)
            1645504557321206042154969182557350504982735865633579863348609023) (F C C'))
        p.rows p.i fun _ => 0 := rfl
    rw [h, sizeRows_eq]
    simp only [sizeForce_eq, add_zero]
    rw [ih]
    congr 1
    funext C C'
    rw [land_mask _ 210 (by norm_num), land_mask _ (210*p.len)
      (M := Nat.pred (Nat.pow 2 (Nat.mul 210 p.len))) rfl, shift_right, shift_right,
      List.map_cons, List.sum_cons, add_comm (sizeBlockRaw p C C'), add_assoc]
    rfl

end LonelyRunner.Gain55
