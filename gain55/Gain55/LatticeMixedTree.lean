module

public import Gain55.LatticeMixedFinite

@[expose] public section

/-!
A block tree for the comparison `MixedContinuous`. The bound on a rectangle is monotone under
inclusion, so one evaluation bounds all squares of a block, and a block whose bound is at most r₀
contributes nothing. This leaves about 4·10⁵ evaluations, which the kernel can carry out. The
definitions use the primitive operations on natural numbers and evaluate arguments before use.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-! ### Evaluation -/

/-- f n, where the kernel evaluates n first. -/
def mixForce (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun k _ => f (Nat.succ k)) n

/-- if b then s else t. -/
def mixIf (b : Bool) (s t : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) t s b

/-- mixVal for v < 2x, with the table packed into one number B, 20 bits per entry. -/
def mixFastVal (B h x v : ℕ) : ℕ :=
  mixForce (Nat.mul v h) fun u => mixForce (Nat.shiftRight B (Nat.mul 20 (Nat.div u x))) fun e =>
    mixForce (Nat.mod e 1048576) fun p => Nat.add (Nat.mul p x)
      (Nat.mul (Nat.mod u x) (Nat.sub (Nat.mod (Nat.shiftRight e 20) 1048576) p))

/-- An upper bound for mixCellTerm with at most two divisions. -/
def mixFastTerm (B h x X y Y d : ℕ) : ℕ :=
  mixIf (Nat.ble (Nat.add (Nat.mul 3 X) Y) d) 0
  (Nat.sub
    (mixIf (Nat.ble (Nat.mul 3 x) (Nat.add d Y)) 100000
      (Nat.succ (Nat.div (mixFastVal B h x (Nat.sub (Nat.add d Y) x)) (Nat.mul 10 x))))
    (mixIf (Nat.ble d (Nat.add x y)) (Nat.div (Nat.mul (Nat.sub (Nat.add x y) d) 100000) x)
      (mixIf (Nat.ble d (Nat.add X Y)) 0
        (Nat.div (mixFastVal B h X (Nat.sub d (Nat.add X Y))) (Nat.mul 10 X)))))

/-- A node of the tree, the block of side 2^m at (i,j). Only squares with lo ≤ i < hi and j < ny
count. Here q₁, q₂, q₃ are 6R, 12R, 24R, k is the cutoff and fl is r₀. A block of side at most
2^stop is not divided further. -/
def mixNode (B h q₁ q₂ q₃ k fl stop lo hi ny m : ℕ) (ih : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  mixForce (Nat.shiftLeft 1 m) fun w =>
  mixIf (Nat.ble hi i) 0 (mixIf (Nat.ble (Nat.add i w) lo) 0 (mixIf (Nat.ble ny j) 0
  (mixForce (Nat.mul 6 j) fun j₆ =>
   mixForce (mixIf (Nat.ble j₆ 18) k (Nat.sub (Nat.add k j₆) 18)) fun y =>
   mixForce (Nat.add k (Nat.add j₆ (Nat.mul 6 w))) fun Y₀ =>
   mixForce (mixIf (Nat.ble q₂ Y₀) q₂ Y₀) fun Y =>
   mixForce (Nat.mul 6 i) fun i₆ =>
   mixForce (Nat.sub i₆ 9) fun x =>
   mixForce (Nat.add i₆ (Nat.add (Nat.mul 6 w) 9)) fun X₀ =>
   mixForce (mixIf (Nat.ble k X₀) k X₀) fun X =>
   mixForce (Nat.mul (Nat.add (mixFastTerm B h x X y Y q₂) (mixFastTerm B h x X y Y q₃)) q₁)
    fun a => mixIf (Nat.ble a (Nat.mul fl y)) 0
    (mixIf (Nat.ble m stop) (Nat.mul (Nat.mul w w) (Nat.sub (Nat.succ (Nat.div a y)) fl))
     (mixForce (Nat.shiftRight w 1) fun u => mixForce (Nat.add i u) fun i' =>
      mixForce (Nat.add j u) fun j' =>
      Nat.add (Nat.add (ih i j) (ih i' j)) (Nat.add (ih i j') (ih i' j')))))))

/-- The tree with root of side 2^(n-1) at (i,j). -/
def mixTree (B h q₁ q₂ q₃ k fl stop lo hi ny : ℕ) (n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun m ih => mixNode B h q₁ q₂ q₃ k fl stop lo hi ny m ih) n

theorem mixForce_eq (n : ℕ) (f : ℕ → ℕ) : mixForce n f = f n := by cases n <;> rfl

theorem mixIf_eq (b : Bool) (s t : ℕ) : mixIf b s t = if b then s else t := by cases b <;> rfl

private theorem ble_eq (m n : ℕ) : Nat.ble m n = decide (m ≤ n) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]

/-! ### Monotonicity -/

variable {a : List ℕ}

private theorem div_mono_cross {m n x y : ℕ} (hy : 0 < y) (h : m*y ≤ n*x) : m/x ≤ n/y := by
  rcases x.eq_zero_or_pos with rfl|hx
  · simp
  rw [Nat.le_div_iff_mul_le hy]
  refine Nat.le_of_mul_le_mul_right ?_ hx
  calc m/x*y*x = m/x*x*y := by ring
    _ ≤ m*y := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ n*x := h

private theorem up_mono_cross {m n x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : m*y ≤ n*x) :
    mixUp m x ≤ mixUp n y := by
  refine mixUp_le hx (Nat.le_of_mul_le_mul_right ?_ hy)
  have : n ≤ mixUp n y*y := by
    have := mixUp_ge n hy
    rw [div_le_iff₀ (by exact_mod_cast hy)] at this
    exact_mod_cast this
  calc m*y ≤ n*x := h
    _ ≤ mixUp n y*y*x := Nat.mul_le_mul_right _ this
    _ = mixUp n y*x*y := by ring

private theorem val_cross (h : MixTable a) {x y u v : ℕ} (hx : 0 < x) (hy : 0 < y)
    (huv : u*y ≤ v*x) : mixVal a x u*y ≤ mixVal a y v*x := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have huv' : (u:ℝ)*y ≤ v*x := by exact_mod_cast huv
  have : (mixVal a x u*y : ℝ) ≤ mixVal a y v*x := by
    rw [mixVal_eq h hx, mixVal_eq h hy]
    have := h.profile.mono ((div_le_div_iff₀ hx' hy').mpr huv')
    calc 1000000*(x:ℝ)*tableProfile a (u/x)*y = 1000000*x*y*tableProfile a (u/x) := by ring
      _ ≤ 1000000*x*y*tableProfile a (v/y) := by gcongr
      _ = _ := by ring
  exact_mod_cast this

/-- The top term of mixCellTerm. -/
private def top (a : List ℕ) (x Y d : ℕ) : ℕ :=
  if x = 0 then 100000 else mixUp (mixVal a x (d+Y-x)) (10*x)

private theorem top_le (h : MixTable a) (x Y d : ℕ) : top a x Y d ≤ 100000 := by
  unfold top
  split_ifs with hx
  · exact le_rfl
  · refine mixUp_le (by omega) ((mixVal_le h (by omega) _).trans (by omega))

private theorem top_mono (h : MixTable a) {x x' Y Y' d : ℕ} (hx : x' ≤ x) (hY : Y ≤ Y') :
    top a x Y d ≤ top a x' Y' d := by
  rcases x'.eq_zero_or_pos with rfl|hx'
  · exact (top_le h _ _ _).trans (le_of_eq (by simp [top]))
  have hx0 : 0 < x := by omega
  rw [top, top, ite_eq_right hx0.ne', ite_eq_right hx'.ne']
  refine up_mono_cross (by omega) (by omega) ?_
  have := val_cross h hx0 hx' (u := d+Y-x) (v := d+Y'-x') (Nat.mul_le_mul (by omega) hx)
  calc _ = 10*(mixVal a x (d+Y-x)*x') := by ring
    _ ≤ 10*(mixVal a x' (d+Y'-x')*x) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

private theorem linear_mono {x x' y y' d : ℕ} (hx : x' ≤ x) (hy : y' ≤ y) (hd : y ≤ d) :
    (x'+y'-d)*100000/x' ≤ (x+y-d)*100000/x := by
  rcases x'.eq_zero_or_pos with rfl|hx'
  · simp
  refine div_mono_cross (by omega) ?_
  rcases le_total (x'+y') d with h|h
  · rw [Nat.sub_eq_zero_of_le h]; simp
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hx
  have e₁ : x'+y'-(y'+t+e) = s := by omega
  have e₂ : x'+r+(y'+t)-(y'+t+e) = s+t+r := by omega
  rw [e₁, e₂]
  have : s ≤ x' := by omega
  nlinarith [Nat.mul_le_mul_right r this, Nat.zero_le (t*x')]

private theorem bottom_mono (h : MixTable a) {X X' Y Y' d : ℕ} (hX0 : 0 < X) (hX : X ≤ X')
    (hY : Y ≤ Y') :
    mixVal a X' (d-(X'+Y'))/(10*X') ≤ mixVal a X (d-(X+Y))/(10*X) := by
  refine div_mono_cross (by omega) ?_
  have := val_cross h (by omega : 0 < X') hX0 (u := d-(X'+Y')) (v := d-(X+Y))
    (Nat.mul_le_mul (by omega) hX)
  calc _ = 10*(mixVal a X' (d-(X'+Y'))*X) := by ring
    _ ≤ 10*(mixVal a X (d-(X+Y))*X') := Nat.mul_le_mul_left _ this
    _ = _ := by ring

theorem mixCellTerm_mono (h : MixTable a) {x X y Y x' X' y' Y' d : ℕ} (hX0 : 0 < X) (hx : x' ≤ x)
    (hX : X ≤ X') (hy : y' ≤ y) (hY : Y ≤ Y') (hd : y ≤ d) :
    mixCellTerm a x X y Y d ≤ mixCellTerm a x' X' y' Y' d :=
  tsub_le_tsub (top_mono h hx hY) (max_le_max (bottom_mono h hX0 hX hY) (linear_mono hx hy hd))

/-! ### Soundness -/

/-- B packs the table with half length h. -/
def MixPacked (a : List ℕ) (B h : ℕ) : Prop :=
  tablePieces a/2 = h ∧ ∀ i ≤ tablePieces a, (B >>> (20*i)) % 1048576 = a.getD i 0

instance (a : List ℕ) (B h : ℕ) : Decidable (MixPacked a B h) := by
  unfold MixPacked; infer_instance

variable {B h : ℕ}

private theorem fastVal_eq (ht : MixTable a) (hB : MixPacked a B h) {x v : ℕ} (hx : 0 < x)
    (hv : v < 2*x) : mixFastVal B h x v = mixVal a x v := by
  obtain ⟨rfl,hB⟩ := hB
  have hj : v*(tablePieces a/2)/x < tablePieces a := by
    obtain ⟨m,hm⟩ := ht.2.2.1
    have hm0 : 0 < m := by have := ht.1.1; omega
    rw [Nat.div_lt_iff_lt_mul hx, hm, Nat.mul_div_cancel_left _ (by norm_num)]
    nlinarith
  have h₁ := hB _ hj.le
  have h₂ := hB _ (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ, Nat.shiftRight_add] at h₂
  unfold mixFastVal
  simp only [mixForce_eq]
  have e : v*(tablePieces a/2) - v*(tablePieces a/2)/x*x = v*(tablePieces a/2) % x := by
    have := Nat.div_add_mod' (v*(tablePieces a/2)) x
    omega
  rw [mixVal, ite_eq_right (by omega), e, ← h₁, ← Nat.succ_eq_add_one, ← h₂]
  rfl

/-- The fast evaluation bounds the term of any rectangle contained in [x',X']×[y',Y']. -/
theorem mixFastTerm_ge (ht : MixTable a) (hB : MixPacked a B h) {x X y Y d : ℕ} (hX : 0 < X) :
    mixCellTerm a x X y Y d ≤ mixFastTerm B h x X y Y d := by
  have ht' : mixCellTerm a x X y Y d =
      top a x Y d - max (mixVal a X (d-(X+Y))/(10*X)) ((x+y-d)*100000/x) := rfl
  rw [mixFastTerm, ht']
  simp only [mixIf_eq, ble_eq, decide_eq_true_eq, Nat.add_eq, Nat.mul_eq]
  by_cases h₁ : 3*X+Y ≤ d
  · have hv : mixVal a X (d-(X+Y)) = 1000000*X := by rw [mixVal, ite_eq_left (by omega)]
    have : mixVal a X (d-(X+Y))/(10*X) = 100000 := by
      rw [hv, show 1000000*X = 100000*(10*X) by ring, Nat.mul_div_cancel _ (by omega)]
    rw [this]
    have := top_le ht x Y d
    have := le_max_left 100000 ((x+y-d)*100000/x)
    omega
  rw [ite_eq_right h₁]
  refine tsub_le_tsub ?_ ?_
  · split_ifs with h₂
    · exact top_le ht x Y d
    · have hx : 0 < x := by omega
      have e : mixFastVal B h x (Nat.sub (d+Y) x) = mixVal a x (d+Y-x) :=
        fastVal_eq ht hB hx (by omega : d+Y-x < 2*x)
      rw [e, top, ite_eq_right hx.ne']
      refine mixUp_le (by omega) ?_
      rw [Nat.succ_mul]
      exact (Nat.lt_div_mul_add (by omega)).le
  · split_ifs with h₃ h₄
    · exact le_max_right _ _
    · exact Nat.zero_le _
    · have e : mixFastVal B h X (Nat.sub d (X+Y)) = mixVal a X (d-(X+Y)) :=
        fastVal_eq ht hB hX (by omega : d-(X+Y) < 2*X)
      rw [e]
      exact le_max_left _ _

/-- The numerator of the bound on the block of side w at (i,j), and its lowest ordinate. -/
private def blockY (k j : ℕ) : ℕ := if 6*j ≤ 18 then k else k+6*j-18

private def blockA (B h R k w i j : ℕ) : ℕ :=
  (mixFastTerm B h (6*i-9) (if k ≤ 6*i+(6*w+9) then k else 6*i+(6*w+9)) (blockY k j)
      (if 12*R ≤ k+(6*j+6*w) then 12*R else k+(6*j+6*w)) (12*R) +
    mixFastTerm B h (6*i-9) (if k ≤ 6*i+(6*w+9) then k else 6*i+(6*w+9)) (blockY k j)
      (if 12*R ≤ k+(6*j+6*w) then 12*R else k+(6*j+6*w)) (24*R))*(6*R)

private theorem node_eq (B h R k fl stop lo hi ny m i j : ℕ) (ih : ℕ → ℕ → ℕ) :
    mixNode B h (6*R) (12*R) (24*R) k fl stop lo hi ny m ih i j =
      if hi ≤ i then 0 else if i+2^m ≤ lo then 0 else if ny ≤ j then 0 else
      if blockA B h R k (2^m) i j ≤ fl*blockY k j then 0 else
      if m ≤ stop then 2^m*2^m*(blockA B h R k (2^m) i j/blockY k j+1-fl) else
      ih i j + ih (i+2^m/2) j + (ih i (j+2^m/2) + ih (i+2^m/2) (j+2^m/2)) := by
  have e₁ : Nat.shiftLeft 1 m = 2^m := Nat.one_shiftLeft m
  have e₂ : Nat.shiftRight (2^m) 1 = 2^m/2 := rfl
  unfold mixNode
  simp only [mixForce_eq, mixIf_eq, ble_eq, decide_eq_true_eq, e₁, e₂]
  rfl

/-- The bound of a block is a bound for each of its squares. -/
private theorem square_le {c : MixColumn} (ht : MixTable c.table) (hB : MixPacked c.table B h)
    {R g k w i j i' j' : ℕ} (hk : 8*R/g = k) (hk0 : 0 < k) (hkR : k ≤ 12*R)
    (hi : i ≤ i') (hi' : i' < i+w) (hj : j ≤ j') (hj' : j' < j+w) (hy : k+6*j' ≤ 12*R+18) :
    mixSquare c R g i' j' ≤ mixUp (blockA B h R k w i j) (blockY k j) - c.floor := by
  rw [mixSquare, hk]
  refine tsub_le_tsub_right ?_ _
  have hY0 : 0 < blockY k j := by unfold blockY; split_ifs <;> omega
  have hYle : blockY k j ≤ max k (k+6*j'-18) := by unfold blockY; split_ifs <;> omega
  have hX : min k (6*i'+15) ≤ if k ≤ 6*i+(6*w+9) then k else 6*i+(6*w+9) := by
    split_ifs <;> omega
  have hY : min (12*R) (k+6*j'+6) ≤
      if 12*R ≤ k+(6*j+6*w) then 12*R else k+(6*j+6*w) := by split_ifs <;> omega
  have hX0 : 0 < min k (6*i'+15) := by omega
  have key (d : ℕ) (hd : 12*R ≤ d) := (mixCellTerm_mono ht (d := d) hX0
    (by omega : 6*i-9 ≤ 6*i'-9) hX hYle hY (by omega)).trans
      (mixFastTerm_ge ht hB (hX0.trans_le hX))
  rw [mixCell, show 2*(6*R) = 12*R by ring, show 4*(6*R) = 24*R by ring]
  refine up_mono_cross (by omega) hY0 (Nat.mul_le_mul ?_ hYle)
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (key _ le_rfl) (key _ (by omega)))

/-- The sum over a block of the squares in range. -/
private def blockSum (f : ℕ → ℕ → ℕ) (m i j : ℕ) : ℕ :=
  ∑ a ∈ range (2^m), ∑ b ∈ range (2^m), f (i+a) (j+b)

private theorem blockSum_succ (f : ℕ → ℕ → ℕ) (m i j : ℕ) : blockSum f (m+1) i j =
    blockSum f m i j + blockSum f m (i+2^m) j +
      (blockSum f m i (j+2^m) + blockSum f m (i+2^m) (j+2^m)) := by
  unfold blockSum
  rw [pow_succ, mul_two, sum_range_add]
  simp only [sum_range_add, sum_add_distrib, add_assoc]
  ring

private theorem blockSum_le {f : ℕ → ℕ → ℕ} {m i j v : ℕ}
    (hv : ∀ a < 2^m, ∀ b < 2^m, f (i+a) (j+b) ≤ v) : blockSum f m i j ≤ 2^m*2^m*v := by
  refine (sum_le_sum fun a ha => sum_le_sum fun b hb =>
    hv a (mem_range.mp ha) b (mem_range.mp hb)).trans (le_of_eq ?_)
  simp only [sum_const, card_range, smul_eq_mul]
  ring

private theorem tree_ge {c : MixColumn} (ht : MixTable c.table) (hB : MixPacked c.table B h)
    {R g k ny : ℕ} (hk : 8*R/g = k) (hk0 : 0 < k) (hkR : k ≤ 12*R) (hny : k+6*ny ≤ 12*R+24)
    (stop lo hi m : ℕ) : ∀ i j, blockSum (fun i j => if lo ≤ i ∧ i < hi ∧ j < ny then
      mixSquare c R g i j else 0) m i j ≤
        mixTree B h (6*R) (12*R) (24*R) k c.floor stop lo hi ny (m+1) i j := by
  set f : ℕ → ℕ → ℕ := fun i j => if lo ≤ i ∧ i < hi ∧ j < ny then mixSquare c R g i j else 0
  have zero {m i j : ℕ} (h0 : ∀ a < 2^m, ∀ b < 2^m, f (i+a) (j+b) ≤ 0) : blockSum f m i j ≤ 0 :=
    (blockSum_le h0).trans (by simp)
  have out {i j : ℕ} (hn : ¬(lo ≤ i ∧ i < hi ∧ j < ny)) : f i j ≤ 0 := (ite_eq_right hn).le
  have node (m i j : ℕ) (ih : ℕ → ℕ → ℕ) (hrec : stop < m → blockSum f m i j ≤
      ih i j + ih (i+2^m/2) j + (ih i (j+2^m/2) + ih (i+2^m/2) (j+2^m/2))) :
      blockSum f m i j ≤ mixNode B h (6*R) (12*R) (24*R) k c.floor stop lo hi ny m ih i j := by
    rw [node_eq]
    have hY0 : 0 < blockY k j := by unfold blockY; split_ifs <;> omega
    have hf : ∀ a < 2^m, ∀ b < 2^m,
        f (i+a) (j+b) ≤ mixUp (blockA B h R k (2^m) i j) (blockY k j) - c.floor := by
      intro a ha b hb
      by_cases hin : lo ≤ i+a ∧ i+a < hi ∧ j+b < ny
      · exact (ite_eq_left hin).le.trans (square_le ht hB hk hk0 hkR (by omega) (by omega)
          (by omega) (by omega) (by omega))
      · exact (out hin).trans (Nat.zero_le _)
    split_ifs with h₁ h₂ h₃ h₄ h₅
    · exact zero fun a _ b _ => out (by omega)
    · exact zero fun a ha b _ => out (by omega)
    · exact zero fun a _ b _ => out (by omega)
    · refine zero fun a ha b hb => (hf a ha b hb).trans ?_
      have := mixUp_le hY0 h₄
      omega
    · refine blockSum_le fun a ha b hb => (hf a ha b hb).trans (tsub_le_tsub_right ?_ _)
      refine mixUp_le hY0 ?_
      rw [Nat.succ_mul]
      exact (Nat.lt_div_mul_add hY0).le
    · exact hrec (by omega)
  induction m with
  | zero => exact fun i j => node 0 i j _ fun h => absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    refine fun i j => node (m+1) i j _ fun _ => ?_
    rw [blockSum_succ, show 2^(m+1)/2 = 2^m by rw [pow_succ]; omega]
    exact Nat.add_le_add (Nat.add_le_add (ih i j) (ih _ j)) (Nat.add_le_add (ih i _) (ih _ _))

/-- The sum over the strip lo ≤ i < hi is at most the value of the tree. -/
theorem mixStrip_le {c : MixColumn} (ht : MixTable c.table) (hB : MixPacked c.table B h)
    {R g k ny : ℕ} (hk : 8*R/g = k) (hk0 : 0 < k) (hkR : k ≤ 12*R) (hny : k+6*ny ≤ 12*R+24)
    {lo hi m : ℕ} (hhi : hi ≤ 2^m) (hnm : ny ≤ 2^m) (stop : ℕ) :
    ∑ i ∈ Ico lo hi, ∑ j ∈ range ny, mixSquare c R g i j ≤
      mixTree B h (6*R) (12*R) (24*R) k c.floor stop lo hi ny (m+1) 0 0 := by
  refine le_trans (le_of_eq ?_) (tree_ge ht hB hk hk0 hkR hny stop lo hi m 0 0)
  unfold blockSum
  simp only [zero_add]
  have hs : Ico lo hi = (range (2^m)).filter fun i => lo ≤ i ∧ i < hi := by
    ext i; simp only [mem_Ico, mem_filter, mem_range]; omega
  have hs' : range ny = (range (2^m)).filter fun j => j < ny := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [hs, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [hs', sum_filter]
    exact sum_congr rfl fun j _ => by simp only [hi.1, hi.2, true_and]
  · exact (sum_eq_zero fun j _ => ite_eq_right fun h => hi ⟨h.1, h.2.1⟩).symm

end LonelyRunner.Gain55
