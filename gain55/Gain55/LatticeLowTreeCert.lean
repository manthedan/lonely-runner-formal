module

public import Gain55.LatticeLowTree

@[expose] public section

/-!
The certificate of `LatticeLowTree` and its matrix. A mesh cuts (0,4/3] into blocks of b cells of
length 1/q. The residues modulo six fall into the classes {1,5}, {2,4}, {3}, {0}, so the matrix
has four rows for each block. `treeTotal_bound` is the bound for a double sum whose points have
weights in [0,1], prescribed total weight and a bounded number of points in each row.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-! ### The certificate -/

/-- The excess of E over the thresholds, with the share of the row p. -/
def certWeight (E : ℕ → ℕ → ℕ) (t σ : ℕ → ℕ) (p q : ℕ) : ℕ :=
  (31+σ p-σ q)*(E p q-(t p+t q))

/-- The bound for the row p. Here S = a/b is the total weight and c_q the capacity of q. -/
def certRow (E : ℕ → ℕ → ℕ) (t σ c : ℕ → ℕ) (n a b p : ℕ) : ℕ :=
  62*a*t p + b*∑ q ∈ range n, c q*certWeight E t σ p q

private theorem certWeight_add {E : ℕ → ℕ → ℕ} {t σ : ℕ → ℕ} (hE : ∀ p q, E p q = E q p)
    (hσ : ∀ p, σ p ≤ 31) (p q : ℕ) :
    certWeight E t σ p q + certWeight E t σ q p = 62*(E p q-(t p+t q)) := by
  have h₁ := hσ p
  have h₂ := hσ q
  rw [certWeight, certWeight, hE q p, add_comm (t q), ← add_mul]
  congr 1
  omega

private theorem cert_fiber {ι : Type*} {s : Finset ι} {X : ι → ℕ} {n : ℕ} {c : ℕ → ℕ}
    (hX : ∀ i ∈ s, X i < n) (hc : ∀ p < n, (s.filter fun i => X i = p).card ≤ c p) (F : ℕ → ℕ) :
    ∑ i ∈ s, F (X i) ≤ ∑ p ∈ range n, c p*F p := by
  rw [← sum_fiberwise_of_maps_to (t := range n) (g := X) fun i hi => mem_range.mpr (hX i hi)]
  refine sum_le_sum fun p hp => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hc p (mem_range.mp hp))

/-- A symmetric double sum is bounded by one optimization over the rows, for any thresholds t, any
shares σ and any T. -/
theorem cert_bound {ι : Type*} {s : Finset ι} {w : ι → ℝ} {X : ι → ℕ} {n a b : ℕ} {f : ι → ι → ℝ}
    {E : ℕ → ℕ → ℕ} {t σ c : ℕ → ℕ} (hE : ∀ p q, E p q = E q p) (hσ : ∀ p, σ p ≤ 31)
    (hw : ∀ i ∈ s, w i ∈ Set.Icc (0:ℝ) 1) (hs : b*∑ i ∈ s, w i = a) (hX : ∀ i ∈ s, X i < n)
    (hc : ∀ p < n, (s.filter fun i => X i = p).card ≤ c p)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i j ≤ E (X i) (X j)) (T : ℕ) :
    31*(b:ℝ)^2*∑ i ∈ s, ∑ j ∈ s, w i*w j*f i j ≤
      ((a*T + b*∑ p ∈ range n, c p*(certRow E t σ c n a b p - T) : ℕ):ℝ) := by
  let v (i j : ι) : ℝ := certWeight E t σ (X i) (X j)
  have h₁ (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) : 62*(w i*w j*f i j) ≤
      62*(w i*t (X i)*w j + w j*t (X j)*w i) + (w i*v i j + w j*v j i) := by
    obtain ⟨hi₀, hi₁⟩ := hw i hi
    obtain ⟨hj₀, hj₁⟩ := hw j hj
    have e : v i j + v j i = 62*(E (X i) (X j)-(t (X i)+t (X j)) : ℕ) := by
      have := certWeight_add (t := t) hE hσ (X i) (X j)
      simp only [v]
      exact_mod_cast this
    have h₂ : (E (X i) (X j) : ℝ) ≤ t (X i) + t (X j) + (E (X i) (X j)-(t (X i)+t (X j)) : ℕ) := by
      exact_mod_cast le_add_tsub
    have h₃ := mul_le_mul_of_nonneg_left ((hf i hi j hj).trans h₂) (mul_nonneg hi₀ hj₀)
    have hv : 0 ≤ v i j := Nat.cast_nonneg _
    have hv' : 0 ≤ v j i := Nat.cast_nonneg _
    have h₄ : w i*w j*v i j ≤ w i*v i j := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hv hj₁) hi₀
    have h₅ : w i*w j*v j i ≤ w j*v j i := by
      rw [mul_comm (w i), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hv' hi₁) hj₀
    have h₆ : w i*w j*v i j + w i*w j*v j i =
        62*(w i*w j*(E (X i) (X j)-(t (X i)+t (X j)) : ℕ)) := by rw [← mul_add, e]; ring
    linarith
  have h₂ : 31*∑ i ∈ s, ∑ j ∈ s, w i*w j*f i j ≤
      ∑ i ∈ s, w i*(62*(∑ j ∈ s, w j)*t (X i) + ∑ j ∈ s, v i j) := by
    have h := sum_le_sum fun i hi => sum_le_sum fun j hj => h₁ i hi j hj
    simp only [sum_add_distrib, ← mul_sum] at h
    have e₁ : ∑ i ∈ s, ∑ j ∈ s, w j*t (X j)*w i = ∑ i ∈ s, ∑ j ∈ s, w i*t (X i)*w j := sum_comm
    have e₂ : ∑ i ∈ s, ∑ j ∈ s, w j*v j i = ∑ i ∈ s, w i*∑ j ∈ s, v i j := by
      rw [sum_comm]; exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    have e₃ (D : ℝ) : ∑ i ∈ s, w i*(62*D*t (X i) + ∑ j ∈ s, v i j) =
        62*∑ i ∈ s, w i*t (X i)*D + ∑ i ∈ s, w i*∑ j ∈ s, v i j := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    simp only [← mul_sum] at e₁
    rw [e₃]
    linarith
  have h₃ : b*∑ i ∈ s, w i*(62*(∑ j ∈ s, w j)*t (X i) + ∑ j ∈ s, v i j) ≤
      ∑ i ∈ s, w i*(certRow E t σ c n a b (X i) : ℕ) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h : ∑ j ∈ s, v i j ≤ ((∑ q ∈ range n, c q*certWeight E t σ (X i) q : ℕ):ℝ) := by
      have := cert_fiber hX hc (certWeight E t σ (X i))
      rw [← Nat.cast_sum]
      exact_mod_cast this
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) b)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi).1
    rw [certRow, Nat.cast_add, Nat.cast_mul b, Nat.cast_mul (62*a), Nat.cast_mul 62, ← hs]
    push_cast at h' ⊢
    linarith
  have h₄ := low_select s (fun i => certRow E t σ c n a b (X i)) T hw
  have h₅ : ((∑ i ∈ s, (certRow E t σ c n a b (X i) - T) : ℕ):ℝ) ≤
      (∑ p ∈ range n, c p*(certRow E t σ c n a b p - T) : ℕ) := by
    exact_mod_cast cert_fiber hX hc fun p => certRow E t σ c n a b p - T
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
  calc 31*(b:ℝ)^2*∑ i ∈ s, ∑ j ∈ s, w i*w j*f i j
      = b*(b*(31*∑ i ∈ s, ∑ j ∈ s, w i*w j*f i j)) := by ring
    _ ≤ b*((∑ i ∈ s, w i)*T + (∑ p ∈ range n, c p*(certRow E t σ c n a b p - T) : ℕ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hb
        have := mul_le_mul_of_nonneg_left h₂ hb
        linarith
    _ = _ := by rw [mul_add, ← mul_assoc, hs, Nat.cast_add, Nat.cast_mul a, Nat.cast_mul b]

/-! ### The matrix -/

/-- The scale q, the cutoff k = 4q/3, the number b of cells in a block, the margin e below a block
and the number n of blocks. -/
structure TreeMesh where
  /-- the number of cells in an interval of length one -/
  q : ℕ
  /-- the cutoff 4q/3 -/
  k : ℕ
  /-- the number of cells in a block -/
  b : ℕ
  /-- the margin below a block -/
  e : ℕ
  /-- the number of blocks -/
  n : ℕ

/-- The lower end of the block i. -/
def TreeMesh.lo (M : TreeMesh) (i : ℕ) : ℕ := Nat.sub (Nat.mul i M.b) M.e

/-- The upper end of the block i. -/
def TreeMesh.hi (M : TreeMesh) (i : ℕ) : ℕ :=
  treeForce (Nat.mul (Nat.succ i) M.b) fun c => treeIf (Nat.ble c M.k) c M.k

/-- The bounds for the blocks i and j with greatest common divisor 1 and 2. -/
def TreeMesh.pair (M : TreeMesh) (i j : ℕ) : ℕ :=
  treeForce (M.lo i) fun x => treeForce (M.hi i) fun X =>
  treeForce (M.lo j) fun y => treeForce (M.hi j) fun Y =>
  Nat.add (treeKernel x X y Y M.q)
    (Nat.shiftLeft (treeKernel x X y Y (Nat.mul 2 M.q)) 20)

/-- All pairs in one number. -/
def TreeMesh.table (M : TreeMesh) : ℕ :=
  treePack (Nat.mul 40 M.n) (fun j => treePack 40 (fun i => M.pair i j) M.n) M.n

/-- The bound for the rows p = 4i+c and q = 4j+d. The classes c = 0, 1, 2, 3 are the residues
{1,5}, {2,4}, {3}, {0} modulo six. -/
def TreeMesh.entry (M : TreeMesh) (p q : ℕ) : ℕ :=
  if 2 ≤ p%4 ∧ 2 ≤ q%4 then 0 else treeKernel (M.lo (p/4)) (M.hi (p/4)) (M.lo (q/4)) (M.hi (q/4))
    (if p%2 = 1 ∧ q%2 = 1 then 2*M.q else M.q)

/-- The threshold of the row p in the packed data A. -/
def treeT (A p : ℕ) : ℕ := Nat.div (treeDigit 24 A p) 32

/-- The share of the row p in the packed data A. -/
def treeS (A p : ℕ) : ℕ := Nat.mod (treeDigit 24 A p) 32

/-- An entry of the column with threshold t and share s, where E = e. -/
def treeCell (A t s p e : ℕ) : ℕ :=
  treeForce (treeDigit 24 A p) fun z =>
    Nat.mul (Nat.sub (Nat.add 31 (Nat.mod z 32)) s) (Nat.sub e (Nat.add (Nat.div z 32) t))

/-- The column q, packed with W bits per entry. Here K is the table and n the number of blocks. -/
def treeCol (n K A W q : ℕ) : ℕ :=
  treeForce (treeDigit (Nat.mul 40 n) K (Nat.div q 4)) fun r =>
  treeForce (treeT A q) fun t => treeForce (treeS A q) fun s =>
  treePack (Nat.mul W 4) (fun i =>
    treeForce (treeDigit 40 r i) fun e => treeForce (Nat.mod e 1048576) fun e₁ =>
    treeForce (treeIf (Nat.beq (Nat.mod q 2) 1) (Nat.shiftRight e 20) e₁) fun e₂ =>
    treeForce (Nat.mul 4 i) fun p => Nat.add (treeCell A t s p e₁)
      (Nat.add (Nat.shiftLeft (treeCell A t s (Nat.add p 1) e₂) W)
        (treeIf (Nat.ble 2 (Nat.mod q 4)) 0
          (Nat.add (Nat.shiftLeft (treeCell A t s (Nat.add p 2) e₁) (Nat.mul W 2))
            (Nat.shiftLeft (treeCell A t s (Nat.add p 3) e₂) (Nat.mul W 3)))))) n

/-- F applied to the packed thresholds and the list of columns, which are evaluated once. -/
def treeRun (M : TreeMesh) (A W : ℕ) (F : ℕ → List ℕ → ℕ) : ℕ :=
  treeForce A fun A => treeForce M.table fun K =>
  treeForce (treePack W (treeT A) (Nat.mul 4 M.n)) fun t =>
    treeList (treeCol M.n K A W) (F t) (Nat.mul 4 M.n) []

/-- The bound of the certificate from the packed thresholds t, the columns l and the list c of
capacities. -/
def treeTotal (W a b T t : ℕ) (l c : List ℕ) : ℕ :=
  Nat.add (Nat.mul a T) (Nat.mul b (treeForce (Nat.pow 2 W) fun M =>
    treeForce (Nat.add (Nat.mul (Nat.mul 62 a) t) (Nat.mul b (treeDot c l)))
      (treeOuter M W T c)))

theorem TreeMesh.entry_comm (M : TreeMesh) (p q : ℕ) : M.entry p q = M.entry q p := by
  simp only [TreeMesh.entry, and_comm (a := 2 ≤ p%4), and_comm (a := p%2 = 1),
    treeKernel_comm (M.lo (p/4))]

private theorem entry_le (M : TreeMesh) (p q : ℕ) : M.entry p q ≤ 100100 := by
  unfold TreeMesh.entry
  split_ifs
  · exact Nat.zero_le _
  all_goals exact treeKernel_le _ _ _ _ _

private theorem pair_lt (M : TreeMesh) (i j : ℕ) : M.pair i j < 2^40 := by
  have h₁ := treeKernel_le (M.lo i) (M.hi i) (M.lo j) (M.hi j) M.q
  have h₂ := treeKernel_le (M.lo i) (M.hi i) (M.lo j) (M.hi j) (2*M.q)
  have e : M.pair i j = treeKernel (M.lo i) (M.hi i) (M.lo j) (M.hi j) M.q +
      treeKernel (M.lo i) (M.hi i) (M.lo j) (M.hi j) (2*M.q) <<< 20 := by
    unfold TreeMesh.pair
    simp only [treeForce_eq]
    rfl
  rw [e, Nat.shiftLeft_eq]
  omega

private theorem pair_digits (M : TreeMesh) (i j : ℕ) :
    M.pair i j % 1048576 = treeKernel (M.lo i) (M.hi i) (M.lo j) (M.hi j) M.q ∧
      M.pair i j >>> 20 = treeKernel (M.lo i) (M.hi i) (M.lo j) (M.hi j) (2*M.q) := by
  have h₁ := treeKernel_le (M.lo i) (M.hi i) (M.lo j) (M.hi j) M.q
  have e : M.pair i j = treeKernel (M.lo i) (M.hi i) (M.lo j) (M.hi j) M.q +
      treeKernel (M.lo i) (M.hi i) (M.lo j) (M.hi j) (2*M.q) <<< 20 := by
    unfold TreeMesh.pair
    simp only [treeForce_eq]
    rfl
  rw [e, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem table_digit (M : TreeMesh) {i j : ℕ} (hi : i < M.n) (hj : j < M.n) :
    treeDigit 40 (treeDigit (40*M.n) M.table j) i = M.pair i j := by
  have h (j : ℕ) : treePack 40 (fun i => M.pair i j) M.n < 2^(40*M.n) := by
    rw [treePack_eq]
    exact treePack_lt fun i _ => pair_lt M i j
  have e : M.table = treePack (40*M.n) (fun j => treePack 40 (fun i => M.pair i j) M.n) M.n := rfl
  rw [e, treePack_eq, treeDigit_sum (fun j _ => h j) hj, treePack_eq,
    treeDigit_sum (fun i _ => pair_lt M i j) hi]

private theorem sum_range_four (f : ℕ → ℕ) (n : ℕ) : ∑ p ∈ range (4*n), f p =
    ∑ i ∈ range n, (f (4*i) + (f (4*i+1) + (f (4*i+2) + f (4*i+3)))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4*(n+1) = 4*n+1+1+1+1 by ring]
    simp only [sum_range_succ, ih]
    ring

/-- The columns are those of the certificate. -/
theorem treeCol_eq (M : TreeMesh) (A W : ℕ) {q : ℕ} (hq : q < 4*M.n) :
    treeCol M.n M.table A W q =
      ∑ p ∈ range (4*M.n), certWeight M.entry (treeT A) (treeS A) p q * 2^(W*p) := by
  have hc (p e : ℕ) : treeCell A (treeT A q) (treeS A q) p e =
      (31+treeS A p-treeS A q)*(e-(treeT A p+treeT A q)) := by
    rw [treeCell, treeForce_eq]; rfl
  rw [treeCol]
  simp only [treeForce_eq, treeIf_eq, hc]
  rw [treePack_eq, sum_range_four]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hd : treeDigit 40 (treeDigit (Nat.mul 40 M.n) M.table (Nat.div q 4)) i = M.pair i (q/4) :=
    table_digit M (j := q/4) hi' (by omega)
  obtain ⟨h₁, h₂⟩ := pair_digits M i (q/4)
  have e₁ : Nat.mod (M.pair i (q/4)) 1048576 = _ := h₁
  have e₂ : Nat.shiftRight (M.pair i (q/4)) 20 = _ := h₂
  have d₀ : 4*i/4 = i := by omega
  have d₁ : (4*i+1)/4 = i := by omega
  have d₂ : (4*i+2)/4 = i := by omega
  have d₃ : (4*i+3)/4 = i := by omega
  have m₀ : (4*i)%4 = 0 ∧ (4*i)%2 = 0 := by omega
  have m₁ : (4*i+1)%4 = 1 ∧ (4*i+1)%2 = 1 := by omega
  have m₂ : (4*i+2)%4 = 2 ∧ (4*i+2)%2 = 0 := by omega
  have m₃ : (4*i+3)%4 = 3 ∧ (4*i+3)%2 = 1 := by omega
  have b₁ : Nat.beq (Nat.mod q 2) 1 = decide (q%2 = 1) := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]; rfl
  have b₂ : Nat.ble 2 (Nat.mod q 4) = decide (2 ≤ q%4) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]; rfl
  have sh (a b : ℕ) : Nat.shiftLeft a b = a*2^b := Nat.shiftLeft_eq a b
  have pw (c : ℕ) : 2^(W*(4*i+c)) = 2^(W*c)*2^(W*4*i) := by rw [← pow_add]; ring_nf
  have pw₀ : 2^(W*(4*i)) = 2^(W*4*i) := by rw [mul_assoc]
  rw [hd, e₁, e₂, b₁, b₂]
  simp only [certWeight, TreeMesh.entry, d₀, d₁, d₂, d₃, m₀.1, m₀.2, m₁.1, m₁.2, m₂.1, m₂.2,
    m₃.1, m₃.2, decide_eq_true_eq, pw, pw₀]
  generalize h₃ : treeKernel _ _ _ _ M.q = K₁
  generalize h₄ : treeKernel _ _ _ _ (2*M.q) = K₂
  by_cases h₅ : q%2 = 1 <;> by_cases h₆ : 2 ≤ q%4 <;>
    simp only [h₅, h₆, h₃, h₄, sh, Nat.add_eq, Nat.mul_eq, ite_true, ite_false, and_true,
      and_false, zero_ne_one, le_refl, Nat.zero_sub, mul_zero, zero_mul] <;> norm_num <;> ring

theorem treeRun_eq (M : TreeMesh) (A W : ℕ) (F : ℕ → List ℕ → ℕ) : treeRun M A W F =
    F (treePack W (treeT A) (4*M.n)) ((List.range (4*M.n)).map (treeCol M.n M.table A W)) := by
  rw [treeRun]
  simp only [treeForce_eq]
  rw [treeList_eq, List.append_nil]
  rfl

/-- The bound of the certificate, evaluated with the packed matrix. -/
theorem treeTotal_eq (M : TreeMesh) (A : ℕ) {W a b : ℕ} (T : ℕ) (c : ℕ → ℕ)
    (h : ∀ p < 4*M.n, certRow M.entry (treeT A) (treeS A) c (4*M.n) a b p < 2^W) :
    treeTotal W a b T (treePack W (treeT A) (4*M.n))
      ((List.range (4*M.n)).map (treeCol M.n M.table A W)) ((List.range (4*M.n)).map c) =
        a*T + b*∑ p ∈ range (4*M.n),
          c p*(certRow M.entry (treeT A) (treeS A) c (4*M.n) a b p - T) := by
  have e : 62*a*treePack W (treeT A) (4*M.n) +
      b*∑ q ∈ range (4*M.n), c q*treeCol M.n M.table A W q =
        ∑ p ∈ range (4*M.n), certRow M.entry (treeT A) (treeS A) c (4*M.n) a b p*2^(W*p) := by
    simp only [certRow, add_mul, sum_add_distrib, treePack_eq, mul_sum, sum_mul]
    congr 1
    · exact sum_congr rfl fun p _ => by ring
    · rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      rw [treeCol_eq M A W (mem_range.mp hq), mul_sum, mul_sum]
      exact sum_congr rfl fun p _ => by ring
  have e' : treeTotal W a b T (treePack W (treeT A) (4*M.n))
      ((List.range (4*M.n)).map (treeCol M.n M.table A W)) ((List.range (4*M.n)).map c) =
        a*T + b*treeForce (2^W) fun m => treeForce (62*a*treePack W (treeT A) (4*M.n) +
          b*treeDot ((List.range (4*M.n)).map c)
            ((List.range (4*M.n)).map (treeCol M.n M.table A W)))
              (treeOuter m W T ((List.range (4*M.n)).map c)) := rfl
  rw [e', treeForce_eq, treeForce_eq, treeDot_eq, e, treeOuter_eq]
  congr 2
  exact sum_congr rfl fun p hp => by rw [treeDigit_sum h (mem_range.mp hp)]

/-- The rows fit into W bits if the capacities are at most C. -/
theorem certRow_lt (M : TreeMesh) (A : ℕ) {W a b C : ℕ} {c : ℕ → ℕ}
    (hc : ∀ q < 4*M.n, c q ≤ C)
    (h : 62*a*2^19 + b*(4*M.n*(C*(62*100100))) < 2^W) (p : ℕ) :
    certRow M.entry (treeT A) (treeS A) c (4*M.n) a b p < 2^W := by
  refine lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul_left _ ?_)) h
  · have := treeDigit_lt 24 A p
    exact (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by omega) |>.le
  · refine (sum_le_card_nsmul _ _ (C*(62*100100)) fun q hq => ?_).trans (by simp)
    have h₁ : treeS A p < 32 := Nat.mod_lt _ (by norm_num)
    exact Nat.mul_le_mul (hc q (mem_range.mp hq)) (Nat.mul_le_mul (by omega)
      ((Nat.sub_le _ _).trans (entry_le M p q)))

/-- The bound for a double sum over points i in the rows X i of the mesh. -/
theorem treeTotal_bound (M : TreeMesh) (A : ℕ) {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    {X : ι → ℕ} {f : ι → ι → ℝ} {c : ℕ → ℕ} {a b W C : ℕ} (T : ℕ)
    (hw : ∀ i ∈ s, w i ∈ Set.Icc (0:ℝ) 1) (hs : b*∑ i ∈ s, w i = a)
    (hX : ∀ i ∈ s, X i < 4*M.n) (hc : ∀ p < 4*M.n, (s.filter fun i => X i = p).card ≤ c p)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i j ≤ M.entry (X i) (X j))
    (hC : ∀ q < 4*M.n, c q ≤ C)
    (h : 62*a*2^19 + b*(4*M.n*(C*(62*100100))) < 2^W) :
    31*(b:ℝ)^2*∑ i ∈ s, ∑ j ∈ s, w i*w j*f i j ≤
      treeTotal W a b T (treePack W (treeT A) (4*M.n))
        ((List.range (4*M.n)).map (treeCol M.n M.table A W)) ((List.range (4*M.n)).map c) := by
  rw [treeTotal_eq M A T c fun p _ => certRow_lt M A hC h p]
  exact cert_bound M.entry_comm
    (fun p => Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))) hw hs hX hc hf T

end LonelyRunner.Gain55
