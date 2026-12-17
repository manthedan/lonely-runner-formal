module

public import Gain55.LatticeLowCells

@[expose] public section

/-!
A sharper certificate for (20a). The double optimization of low.cpp lets the partners of a row be
chosen freely. Here the symmetry of K⁺ is used: from K ≤ (τ_p + τ_q)/2 + W_pq and
2 A_p A_q W_pq ≤ λ_pq A_p m_q W_pq + λ_qp A_q m_p W_pq with λ_pq + λ_qp = 2 one gets a bound by
a single optimization over the rows. The bound is so much smaller that a mesh of about one hundred
blocks suffices. This file gives the certificate and its evaluation in the kernel: numbers
are evaluated before use, and a row of the matrix is packed into one number, so that a product of
the matrix with a vector takes one multiplication per column.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-! ### Evaluation -/

/-- f n, where the kernel evaluates n first. -/
def treeForce (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun k _ => f (Nat.succ k)) n

/-- if b then s else t. -/
def treeIf (b : Bool) (s t : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) t s b

/-- The numbers f 0,...,f (n-1) packed with W bits each. -/
def treePack (W : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i ih => Nat.add ih (Nat.shiftLeft (f i) (Nat.mul W i))) n

/-- The entry i of a packed number. -/
def treeDigit (W x i : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (Nat.mul W i)) (Nat.pow 2 W)

/-- k [f 0,...,f (n-1)], where the kernel evaluates the list first. -/
def treeList (f : ℕ → ℕ) (k : List ℕ → ℕ) (n : ℕ) : List ℕ → ℕ :=
  Nat.rec (motive := fun _ => List ℕ → ℕ) k
    (fun i ih l => treeForce (f i) fun a => ih (a :: l)) n

/-- ∑ c_i l_i. -/
def treeDot (c : List ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0)
    (fun a _ ih l => List.rec (motive := fun _ => ℕ) 0
      (fun b l' _ => Nat.add (Nat.mul a b) (ih l')) l) c

/-- ∑ c_i (x_i - T)₊ for the entries x_i of the packed number x. Here M = 2^W. -/
def treeOuter (M W T : ℕ) (c : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ ih x => Nat.add (Nat.mul a (Nat.sub (Nat.mod x M) T))
      (treeForce (Nat.shiftRight x W) ih)) c

theorem treeForce_eq (n : ℕ) (f : ℕ → ℕ) : treeForce n f = f n := by cases n <;> rfl

theorem treeIf_eq (b : Bool) (s t : ℕ) : treeIf b s t = if b then s else t := by cases b <;> rfl

private theorem ble_eq (m n : ℕ) : Nat.ble m n = decide (m ≤ n) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]

theorem treePack_eq (W : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    treePack W f n = ∑ i ∈ range n, f i * 2^(W*i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih, ← Nat.shiftLeft_eq]
    rfl

theorem treePack_lt {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2^W) :
    ∑ i ∈ range n, f i * 2^(W*i) < 2^(W*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih fun i hi => h i (by omega)
    have h₂ := Nat.mul_le_mul_right (2^(W*n)) (Nat.succ_le_of_lt (h n (by omega)))
    rw [sum_range_succ, Nat.mul_succ, pow_add, mul_comm (2^(W*n))]
    rw [Nat.succ_mul] at h₂
    omega

/-- Packing and reading are inverse as long as the entries fit. -/
theorem treeDigit_sum {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2^W) {i : ℕ}
    (hi : i < n) : treeDigit W (∑ i ∈ range n, f i * 2^(W*i)) i = f i := by
  change (_ >>> (W*i)) % 2^W = _
  rw [Nat.shiftRight_eq_div_pow]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have h₁ := treePack_lt fun j (hj : j < i) => h j (by omega)
  obtain ⟨c, hc⟩ : ∃ c, ∑ j ∈ range k, f (i+1+j) * 2^(W*(i+1+j)) = 2^(W*i)*(2^W*c) := by
    refine ⟨∑ j ∈ range k, f (i+1+j) * 2^(W*j), ?_⟩
    simp only [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show W*(i+1+j) = W*i+(W+W*j) by ring, pow_add, pow_add]
    ring
  have e : ∑ j ∈ range (i+k+1), f j * 2^(W*j) =
      ∑ j ∈ range i, f j * 2^(W*j) + 2^(W*i)*(f i + 2^W*c) := by
    rw [show i+k+1 = i+1+k by ring, sum_range_add, sum_range_succ, hc]
    ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h₁, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h i (by omega))]

theorem treeDigit_lt (W x i : ℕ) : treeDigit W x i < 2^W :=
  Nat.mod_lt _ (Nat.two_pow_pos W)

theorem treeList_eq (f : ℕ → ℕ) (k : List ℕ → ℕ) (n : ℕ) (l : List ℕ) :
    treeList f k n l = k ((List.range n).map f ++ l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have : treeList f k (n+1) l = treeForce (f n) fun a => treeList f k n (a :: l) := rfl
    rw [this, treeForce_eq, ih, List.range_succ]
    simp

theorem treeDot_eq (f g : ℕ → ℕ) (n : ℕ) : treeDot ((List.range n).map f)
    ((List.range n).map g) = ∑ i ∈ range n, f i * g i := by
  rw [← low_sum_range]
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    refine Eq.trans ?_ (List.sum_cons (a := f i * g i)).symm
    rw [← ih]
    rfl

theorem treeOuter_eq (W T : ℕ) (f : ℕ → ℕ) (n x : ℕ) : treeOuter (2^W) W T
    ((List.range n).map f) x = ∑ i ∈ range n, f i * (treeDigit W x i - T) := by
  have key (s : ℕ) : treeOuter (2^W) W T ((List.range' s n).map f) (x >>> (W*s)) =
      ((List.range' s n).map fun i => f i * (treeDigit W x i - T)).sum := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_succ, List.map_cons, List.map_cons, List.sum_cons, ← ih]
      have : treeOuter (2^W) W T (f s :: (List.range' (s+1) n).map f) (x >>> (W*s)) =
        f s * (treeDigit W x s - T) + treeForce (x >>> (W*s) >>> W)
          (treeOuter (2^W) W T ((List.range' (s+1) n).map f)) := rfl
      rw [this, treeForce_eq, ← Nat.shiftRight_add, Nat.mul_succ]
  have := key 0
  rwa [mul_zero, Nat.shiftRight_zero, ← List.range_eq_range', low_sum_range] at this

/-! ### The kernel on a rectangle -/

/-- The table of F in one number, 20 bits per entry. -/
def treeTable : ℕ :=
  0x186a01804316fe3146fa10b900c8b9080d702ffe00000

/-- `lowVal` for v < 2x. -/
def treeVal (x v : ℕ) : ℕ :=
  treeForce (Nat.mul 4 v) fun u => treeForce (Nat.shiftRight treeTable
    (Nat.mul 20 (Nat.div u x))) fun e => treeForce (Nat.mod e 1048576) fun p =>
      Nat.add (Nat.mul p x) (Nat.mul (Nat.mod u x)
        (Nat.sub (Nat.mod (Nat.shiftRight e 20) 1048576) p))

/-- One term of `cellBound`, rounded up. The linear term is (z-d)₊, with z = 0 for a plus row. -/
def treeTerm (x X Y z d : ℕ) : ℕ :=
  treeIf (Nat.ble (Nat.add (Nat.mul 3 X) Y) d) 0
  (Nat.sub
    (treeIf (Nat.ble (Nat.mul 3 x) (Nat.add d Y)) 100000
      (Nat.succ (Nat.div (treeVal x (Nat.sub (Nat.add d Y) x)) x)))
    (treeIf (Nat.ble d z) (Nat.div (Nat.mul 100000 (Nat.sub z d)) x)
      (treeIf (Nat.ble d (Nat.add X Y)) 0
        (Nat.div (treeVal X (Nat.sub d (Nat.add X Y))) X))))

/-- `cellBound`, rounded up. Two terms suffice below the cutoff. -/
def treeRow (x X y Y z q : ℕ) : ℕ :=
  Nat.succ (Nat.div (Nat.mul (Nat.add (treeTerm x X Y z (Nat.mul 2 q))
    (treeTerm x X Y z (Nat.mul 4 q))) q) y)

/-- `cellKernel`, rounded up. -/
def treeKernel (x X y Y q : ℕ) : ℕ :=
  treeForce (treeIf (Nat.ble x y) x y) fun a => treeForce (treeIf (Nat.ble x y) y x) fun b =>
  treeForce (treeIf (Nat.ble X Y) X Y) fun A => treeForce (treeIf (Nat.ble X Y) Y X) fun B =>
  treeIf (Nat.ble (Nat.add (Nat.mul 3 B) A) (Nat.mul 2 q)) 0
  (treeIf (Nat.ble a 0) 100100
    (treeForce (Nat.succ (Nat.div (Nat.add (treeRow a A b B (Nat.add a b) q)
      (treeRow b B a A 0 q)) 2)) fun n => treeIf (Nat.ble n 100100) n 100100))

private theorem treeTable_digit : ∀ i ≤ 8, (treeTable >>> (20*i)) % 1048576 =
    lowTable.getD i 0 := by decide +kernel

private theorem treeVal_eq {x v : ℕ} (hx : 0 < x) (hv : v < 2*x) : treeVal x v = lowVal x v := by
  have hi : 4*v/x < 8 := by rw [Nat.div_lt_iff_lt_mul hx]; omega
  have h₁ := treeTable_digit _ hi.le
  have h₂ := treeTable_digit _ (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ, Nat.shiftRight_add] at h₂
  unfold treeVal
  simp only [treeForce_eq]
  rw [lowVal, ite_eq_right (by omega), ← h₁, ← Nat.succ_eq_add_one, ← h₂]
  rfl

private theorem lowVal_le {x : ℕ} (hx : 0 < x) (v : ℕ) : lowVal x v ≤ 100000*x := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have : (lowVal x v : ℝ) ≤ 100000*x := by
    rw [lowVal_eq hx]
    have := mul_le_mul_of_nonneg_left (auxF_pairing.range (v/x)).2 hx'.le
    linarith
  exact_mod_cast this

private theorem upDiv_le_succ (n : ℕ) {d : ℕ} (hd : 0 < d) : upDiv n d ≤ n/d+1 := by
  rw [upDiv, ← Nat.add_div_right _ hd]
  exact Nat.div_le_div_right (by omega)

private theorem upDiv_le {n d k : ℕ} (hd : 0 < d) (h : n ≤ k*d) : upDiv n d ≤ k := by
  rw [upDiv, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

private theorem treeTerm_ge {x X y Y d : ℕ} (hx : 0 < x) (hX : 0 < X) (hd : 0 < d) (p : Bool) :
    upDiv (lowVal x (d+Y-x)) x - max (lowVal X (d-(X+Y))/X)
      (if p then 0 else 100000*(x+y-d)/x) ≤ treeTerm x X Y (if p then 0 else x+y) d := by
  have htop : upDiv (lowVal x (d+Y-x)) x ≤ 100000 := upDiv_le hx (lowVal_le hx _)
  rw [treeTerm]
  simp only [treeIf_eq, ble_eq, decide_eq_true_eq, Nat.add_eq, Nat.mul_eq]
  by_cases h₁ : 3*X+Y ≤ d
  · have : lowVal X (d-(X+Y))/X = 100000 := by
      rw [lowVal, ite_eq_left (by omega), Nat.mul_div_cancel _ hX]
    rw [this]
    have := le_max_left 100000 (if p then 0 else 100000*(x+y-d)/x)
    omega
  rw [ite_eq_right h₁]
  refine tsub_le_tsub ?_ ?_
  · split_ifs with h₂
    · exact htop
    · have e : treeVal x (Nat.sub (d+Y) x) = lowVal x (d+Y-x) :=
        treeVal_eq hx (by omega : d+Y-x < 2*x)
      rw [e]
      exact upDiv_le_succ _ hx
  · have e (h : ¬d ≤ X+Y) : treeVal X (Nat.sub d (X+Y)) = lowVal X (d-(X+Y)) :=
      treeVal_eq hX (by omega : d-(X+Y) < 2*X)
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with h₃ h₄
      · exact le_max_right _ _
      · exact Nat.zero_le _
      · rw [e h₄]; exact le_max_left _ _
    · simp only [↓reduceIte]
      rw [ite_eq_right (by omega)]
      split_ifs with h₄
      · exact Nat.zero_le _
      · rw [e h₄]; exact le_max_left _ _

private theorem treeRow_ge {x X y Y q : ℕ} (hx : 0 < x) (hX : 0 < X) (hy : 0 < y) (hq : 0 < q)
    (h : 3*X+Y < 6*q) (p : Bool) :
    cellBound x X y Y q p ≤ treeRow x X y Y (if p then 0 else x+y) q := by
  rw [cellBound, low_sum_range]
  refine (upDiv_le_succ _ hy).trans (Nat.succ_le_succ (Nat.div_le_div_right
    (Nat.mul_le_mul_right _ ?_)))
  have hM : (3*X+Y)/(2*q) ≤ 2 := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]
    omega
  refine (sum_le_sum_of_subset (range_mono hM)).trans ?_
  rw [sum_range_succ, sum_range_one]
  refine Nat.add_le_add ?_ ?_
  · have := treeTerm_ge (y := y) (Y := Y) hx hX (by omega : 0 < 2*q) p
    rwa [show 2*q*(0+1) = 2*q by ring]
  · have := treeTerm_ge (y := y) (Y := Y) hx hX (by omega : 0 < 4*q) p
    rwa [show 2*q*(1+1) = 4*q by ring]

theorem treeKernel_le (x X y Y q : ℕ) : treeKernel x X y Y q ≤ 100100 := by
  rw [treeKernel]
  simp only [treeForce_eq, treeIf_eq, ble_eq, decide_eq_true_eq]
  split_ifs <;> omega

theorem treeKernel_comm (x X y Y q : ℕ) : treeKernel x X y Y q = treeKernel y Y x X q := by
  have h₁ (a b : ℕ) : (if a ≤ b then a else b) = if b ≤ a then b else a := by
    split_ifs <;> omega
  have h₂ (a b : ℕ) : (if a ≤ b then b else a) = if b ≤ a then a else b := by
    split_ifs <;> omega
  rw [treeKernel, treeKernel]
  simp only [treeForce_eq, treeIf_eq, ble_eq, decide_eq_true_eq]
  rw [h₁ x y, h₂ x y, h₁ X Y, h₂ X Y]

/-- The fast evaluation bounds `cellKernel`. -/
theorem treeKernel_ge {x X y Y q : ℕ} (hx : x ≤ X) (hy : y ≤ Y) (hq : 0 < q) (hX : 3*X ≤ 4*q)
    (hY : 3*Y ≤ 4*q) : cellKernel x X y Y q ≤ treeKernel x X y Y q := by
  have e₁ (a b : ℕ) : (if a ≤ b then a else b) = min a b := (min_def a b).symm
  have e₂ (a b : ℕ) : (if a ≤ b then b else a) = max a b := (max_def a b).symm
  rw [treeKernel, cellKernel]
  simp only [treeForce_eq, treeIf_eq, ble_eq, decide_eq_true_eq, e₁, e₂, Nat.add_eq, Nat.mul_eq]
  split_ifs with h₁ h₂ h₃ h₃
  · exact le_rfl
  · exact le_rfl
  · omega
  · omega
  · rw [min_comm]
    refine min_le_min_right _ ((upDiv_le_succ _ two_pos).trans
      (Nat.succ_le_succ (Nat.div_le_div_right ?_)))
    exact Nat.add_le_add (treeRow_ge (by omega) (by omega) (by omega) hq (by omega) false)
      (treeRow_ge (by omega) (by omega) (by omega) hq (by omega) true)

end LonelyRunner.Gain55
