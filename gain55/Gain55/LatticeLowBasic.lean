module

public import Gain55.LatticeLowDefs
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
Correctness of the parts shared by the two computations of `LatticeLowDefs`. The function
`lowBest` equals its linear programming dual at one threshold, so it bounds every weighted sum
with weights in [0,1] and the prescribed total. The integers of `lowVal` and `lowRow` are the
auxiliary profile and the rows of (3) at rational points, with no error.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-! ### The selection bound -/

/-- `lowBest` is the dual bound a t + b ∑ (c - t)₊ at the first entry t not used in full. -/
theorem lowBest_dual (v : List ℕ) (a b : ℕ) :
    ∃ t, lowBest v a b = a*t + b*(v.map (· - t)).sum := by
  set s := v.insertionSort (· ≥ ·) with hs
  have hp : s.Perm v := List.perm_insertionSort _ v
  have ho : s.Pairwise (· ≥ ·) := List.pairwise_insertionSort _ v
  set j := a/b with hj
  refine ⟨s.getD j 0, ?_⟩
  set t := s.getD j 0 with ht
  rw [← (hp.map _).sum_eq]
  have h₁ : ∀ x ∈ s.take j, t ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp hx
    rcases lt_or_ge j s.length with h|h
    · rw [ht, List.getD_eq_getElem _ _ h]
      exact List.pairwise_iff_getElem.mp ho i j _ h (by omega)
    · rw [ht, List.getD_eq_default _ _ h]; exact Nat.zero_le _
  have h₂ : ∀ x ∈ s.drop j, x ≤ t := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.mp hx
    have h : j < s.length := by omega
    rw [ht, List.getD_eq_getElem _ _ h]
    rcases Nat.eq_zero_or_pos i with rfl|h0
    · simp
    · exact List.pairwise_iff_getElem.mp ho j (j+i) h _ (by omega)
  have key (l : List ℕ) (hl : ∀ x ∈ l, t ≤ x) : (l.map (· - t)).sum + l.length*t = l.sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      have := hl x List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      omega
  have h₃ : ((s.drop j).map (· - t)).sum = 0 := by
    rw [List.sum_eq_zero_iff]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Nat.sub_eq_zero_of_le (h₂ y hy)
  have h₄ : (s.take j).length*t = j*t := by
    rw [List.length_take]
    rcases lt_or_ge j s.length with h|h
    · rw [min_eq_left h.le]
    · rw [ht, List.getD_eq_default _ _ h, mul_zero, mul_zero]
  have h₅ := key _ h₁
  have h₆ : (s.map (· - t)).sum = ((s.take j).map (· - t)).sum := by
    conv_lhs => rw [← List.take_append_drop j s]
    rw [List.map_append, List.sum_append, h₃, add_zero]
  have h₇ : b*j + a % b = a := Nat.div_add_mod a b
  rw [lowBest, ← hs, ← hj, ← ht, h₆, ← h₅, h₄]
  conv_rhs => rw [← h₇]
  ring

/-- The easy half of duality, for weights in [0,1]. -/
theorem low_select {ι : Type*} (s : Finset ι) {w : ι → ℝ} (c : ι → ℕ) (t : ℕ)
    (hw : ∀ i ∈ s, w i ∈ Set.Icc (0:ℝ) 1) :
    ∑ i ∈ s, w i * c i ≤ (∑ i ∈ s, w i)*t + ((∑ i ∈ s, (c i - t) : ℕ):ℝ) := by
  rw [sum_mul, Nat.cast_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨h₀, h₁⟩ := hw i hi
  rcases le_total (c i) t with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) h₀
  · rw [Nat.cast_sub h]
    have : (t:ℝ) ≤ c i := by exact_mod_cast h
    nlinarith

theorem low_sum_range (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl

/-- Weights in [0,1] with total a/b give at most `lowBest`/b. The items s may be placed at any
distinct entries that dominate them. The other entries do no harm. -/
theorem lowBest_select {ι : Type*} {s : Finset ι} {n a b : ℕ} {w f : ι → ℝ} (c : ℕ → ℕ)
    (e : ι → ℕ) (he : Set.InjOn e s) (hn : ∀ i ∈ s, e i < n) (hf : ∀ i ∈ s, f i ≤ c (e i))
    (hw : ∀ i ∈ s, w i ∈ Set.Icc (0:ℝ) 1) (ha : b*∑ i ∈ s, w i = a) :
    b*∑ i ∈ s, w i * f i ≤ lowBest ((List.range n).map c) a b := by
  obtain ⟨t, ht⟩ := lowBest_dual ((List.range n).map c) a b
  rw [ht, List.map_map, low_sum_range]
  have h := (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hw i hi).1).trans
    (low_select s (fun i => c (e i)) t hw)
  have h' : ((∑ i ∈ s, (c (e i) - t) : ℕ):ℝ) ≤ ((∑ i ∈ range n, (c i - t) : ℕ):ℝ) := by
    rw [← sum_image (f := fun i => c i - t) he]
    exact_mod_cast sum_le_sum_of_subset (image_subset_iff.mpr fun i hi => mem_range.mpr (hn i hi))
  refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add_right h' _))
    (Nat.cast_nonneg b)).trans_eq ?_
  rw [mul_add, ← mul_assoc, ha]
  push_cast
  rfl

/-! ### The profile in integers -/

theorem auxF_pairing : PairingProfile auxF 1 := by
  have h := tableProfile_pairing auxTable_valid
  rwa [show tableMass auxTable = 1 by norm_num [tableMass, tablePieces, auxTable]] at h

/-- Linear interpolation between two neighbouring knots. -/
theorem tableProfile_interp {a : List ℕ} (h0 : a.getD 0 0 = 0) {i : ℕ} (hi : i < tablePieces a)
    {t : ℝ} (h₁ : i ≤ tablePieces a * t/2) (h₂ : tablePieces a * t/2 ≤ i+1) :
    tableProfile a t =
      (a.getD i 0 + ((a.getD (i+1) 0 : ℝ) - a.getD i 0)*(tablePieces a * t/2 - i))/1000000 := by
  rw [tableProfile, ← sum_subset (range_subset_range.mpr (Nat.succ_le_of_lt hi)), sum_range_succ,
    min_eq_right (by linarith), max_eq_right (by linarith), add_div, ← tableStep_sum h0]
  · congr 1
    · refine sum_congr rfl fun l hl => ?_
      have : (l:ℝ) + 1 ≤ i := by exact_mod_cast mem_range.mp hl
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    · rw [tableStep]; ring
  · intro l _ hl
    have : (i:ℝ) + 1 ≤ l := by exact_mod_cast not_lt.mp (mem_range.not.mp hl)
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

private theorem auxTable_low : auxTable = lowTable.map (10 * ·) := by decide +kernel

private theorem auxTable_getD (i : ℕ) : auxTable.getD i 0 = 10*lowTable.getD i 0 := by
  rw [auxTable_low, List.getD_map (f := (10 * ·)) (n := i) (d := 0)]

/-- `lowVal` is the profile exactly. -/
theorem lowVal_eq {x : ℕ} (hx : 0 < x) (v : ℕ) : (lowVal x v : ℝ) = 100000*(x*auxF (v/x)) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  unfold lowVal
  split_ifs with h
  · have : (2:ℝ)*x ≤ v := by exact_mod_cast h
    rw [auxF_pairing.right _ ((le_div_iff₀ hx').mpr this)]
    push_cast; ring
  · have hi : 4*v/x < 8 := by rw [Nat.div_lt_iff_lt_mul hx]; omega
    have hk : tablePieces auxTable = 8 := by decide
    have hd : (x:ℝ)*(4*v/x : ℕ) + (4*v % x : ℕ) = 4*v := by
      exact_mod_cast Nat.div_add_mod (4*v) x
    have hm : ((4*v % x : ℕ):ℝ) < x := by exact_mod_cast Nat.mod_lt _ hx
    have hm' : (0:ℝ) ≤ (4*v % x : ℕ) := Nat.cast_nonneg _
    have e : ((8:ℕ):ℝ)*(v/x)/2 = (4*v/x : ℕ) + (4*v % x : ℕ)/(x:ℝ) := by
      field_simp; push_cast; linarith
    have hle : lowTable.getD (4*v/x) 0 ≤ lowTable.getD (4*v/x+1) 0 := by
      have := auxTable_valid.2.2.2 (4*v/x) (by rwa [hk])
      rw [auxTable_getD, auxTable_getD] at this
      omega
    rw [auxF, tableProfile_interp (by decide) (i := 4*v/x) (by rwa [hk]), hk, e,
      auxTable_getD, auxTable_getD]
    · push_cast [Nat.cast_sub hle]
      field_simp
      ring
    · rw [hk, e]
      linarith [div_nonneg hm' hx'.le]
    · rw [hk, e]
      linarith [(div_le_one hx').mpr hm.le]

/-- The same with a truncated difference. -/
theorem lowVal_sub {x : ℕ} (hx : 0 < x) (a b : ℕ) :
    (lowVal x (a-b) : ℝ) = 100000*(x*auxF (((a:ℝ)-b)/x)) := by
  rw [lowVal_eq hx]
  rcases le_total a b with h|h
  · have h' : (a:ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div, auxF_pairing.left 0 le_rfl,
      auxF_pairing.left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg x))]
  · rw [Nat.cast_sub h]

theorem low_cast_sub (a b : ℕ) : ((a-b : ℕ):ℝ) = max 0 ((a:ℝ)-b) := by
  rcases le_total a b with h|h
  · have h' : (a:ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left (by linarith)]
  · have h' : (b:ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_right (by linarith)]

theorem low_le_upDiv (n : ℕ) {d : ℕ} (hd : 0 < d) : (n:ℝ)/d ≤ upDiv n d := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have h := Nat.div_add_mod (n+d-1) d
  have h' := Nat.mod_lt (n+d-1) hd
  have : n ≤ upDiv n d * d := by rw [upDiv, mul_comm]; omega
  exact_mod_cast this

/-! ### The rows -/

variable {x y q : ℕ}

private theorem low_steps (hq : 0 < q) :
    3*((x:ℝ)/q) + (y:ℝ)/q ≤ 2*((((3*x+y)/(2*q) : ℕ):ℝ)+1) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h := Nat.lt_div_mul_add (a := 3*x+y) (b := 2*q) (by omega)
  have : (3:ℝ)*x+y ≤ ((3*x+y)/(2*q) : ℕ)*(2*q) + 2*q := by exact_mod_cast h.le
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ hq']
  linarith

private theorem low_top (hx : 0 < x) (hq : 0 < q) (j : ℕ) :
    auxF ((2*((j:ℝ)+1)+(y:ℝ)/q-(x:ℝ)/q)/((x:ℝ)/q)) = lowVal x (2*q*(j+1)+y-x)/(100000*x) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [lowVal_sub hx, ← mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
  congr 1
  push_cast
  field_simp

private theorem low_bot (hx : 0 < x) (hq : 0 < q) (j : ℕ) :
    auxF ((2*((j:ℝ)+1)-(y:ℝ)/q-(x:ℝ)/q)/((x:ℝ)/q)) = lowVal x (2*q*(j+1)-(x+y))/(100000*x) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [lowVal_sub hx, ← mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

private theorem low_unit (hx : 0 < x) (hq : 0 < q) (a b : ℕ) :
    (x:ℝ)/q * max 0 ((a:ℝ)/(100000*x) - b/(100000*x)) = ((a-b : ℕ):ℝ)/(100000*q) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h : (0:ℝ) < 100000*x := by positivity
  rw [low_cast_sub, ← sub_div]
  nth_rewrite 1 [← zero_div (100000*(x:ℝ))]
  rw [max_div_div_right h.le]
  field_simp

/-- `lowRow` is the sum in (3) exactly. -/
theorem lowRow_eq (hx : 0 < x) (hy : 0 < y) (hq : 0 < q) :
    pairingR auxF 1 1 ((x:ℝ)/q) ((y:ℝ)/q) = lowRow x y q false * q/(100000*(x*y)) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [pairingR_eq_sum auxF_pairing (div_pos hx' hq') (low_steps hq)]
  have h (j : ℕ) : pairingH auxF 1 1 ((x:ℝ)/q) ((y:ℝ)/q) (2*((j:ℝ)+1)) =
      ((lowVal x (2*q*(j+1)+y-x) -
        max (lowVal x (2*q*(j+1)-(x+y))) (100000*(x+y-2*q*(j+1))) : ℕ):ℝ)/(100000*q) := by
    have hl := auxF_pairing.range ((2*((j:ℝ)+1)-(y:ℝ)/q-(x:ℝ)/q)/((x:ℝ)/q))
    rw [← low_unit hx hq, pairingH, low_top hx hq, Nat.cast_max,
      ← max_div_div_right (by positivity), ← low_bot hx hq]
    congr 3
    have e : 1*((x:ℝ)/q+(y:ℝ)/q-2*((j:ℝ)+1))/(1*((x:ℝ)/q)) =
        100000*((x:ℝ)+y-2*q*(j+1))/(100000*x) := by field_simp
    rw [e, Nat.cast_mul, low_cast_sub, Nat.cast_ofNat, mul_max_of_nonneg _ _ (by norm_num),
      ← max_div_div_right (by positivity)]
    push_cast
    rw [mul_zero, zero_div, ← max_assoc, max_eq_left hl.1]
  simp_rw [h, ← sum_div]
  rw [lowRow, low_sum_range]
  push_cast
  field_simp

theorem lowRowPlus_eq (hx : 0 < x) (hy : 0 < y) (hq : 0 < q) :
    pairingRPlus auxF ((x:ℝ)/q) ((y:ℝ)/q) = lowRow x y q true * q/(100000*(x*y)) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [pairingRPlus_eq_sum auxF_pairing (div_pos hx' hq') (low_steps hq)]
  have h (j : ℕ) : pairingHPlus auxF ((x:ℝ)/q) ((y:ℝ)/q) (2*((j:ℝ)+1)) =
      ((lowVal x (2*q*(j+1)+y-x) - max (lowVal x (2*q*(j+1)-(x+y))) 0 : ℕ):ℝ)/(100000*q) := by
    rw [← low_unit hx hq, pairingHPlus, low_top hx hq, low_bot hx hq, max_eq_left (Nat.zero_le _)]
  simp_rw [h, ← sum_div]
  rw [lowRow, low_sum_range]
  push_cast
  field_simp
  rfl

/-! ### The symmetric kernel -/

/-- The kernel does not depend on the order of its arguments. -/
theorem low_kernel_sort (F : ℝ → ℝ) (x y : ℝ) :
    kernelKPlus F x y = kernelKPlus F (min x y) (max x y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    rcases eq_or_ne x y with rfl|h'
    · rfl
    · exact kernelKPlus_symm F h'

/-- No positive index contributes if 3 max(x,y) + min(x,y) ≤ 2. -/
theorem low_kernel_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 3*max x y + min x y ≤ 2) :
    kernelKPlus auxF x y = 0 := by
  have hm := lt_min hx hy
  have hM := hm.trans_le (min_le_max (a := x) (b := y))
  have hl := min_le_max (a := x) (b := y)
  rw [low_kernel_sort, kernelKPlus, ite_eq_left hl,
    pairingR_eq_sum (M := 0) auxF_pairing hm (by simp; linarith),
    pairingRPlus_eq_sum (M := 0) auxF_pairing hM (by simp; linarith)]
  simp

end LonelyRunner.Gain55
