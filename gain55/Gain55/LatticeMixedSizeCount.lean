module

public import Gain55.LatticeMixedSizeForm

@[expose] public section

/-!
The finite sizes of (20b) from a table of upper bounds on the cells of the mesh 1/216. A pair (a,b)
at the scale N = q/211 lies in the cell with the numbers (45576a-1)/q, (45576b-1)/q. Discarding the
pairs with a common factor 2, 3 or 5 gives the signed sum over the divisors of 30, and for each
divisor the number of its multiples in a cell is exact.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-! ### The table as a function -/

/-- The entry of a block at (i,j) for the column k, zero outside the block. -/
def sizeBlockEntry (p : SizeBlock) (k i j : ℕ) : ℕ :=
  if p.i ≤ i ∧ i < p.i+p.rows.length then if p.j ≤ j ∧ j < p.j+p.len then
    sizeDigit (p.rows.getD (i-p.i) 0) (j-p.j) k else 0 else 0

/-- The entry of the table at (i,j) for the column k. -/
def sizeEntry (l : List SizeBlock) (k i j : ℕ) : ℕ := (l.map fun p => sizeBlockEntry p k i j).sum

private theorem range_shift {a n M : ℕ} (h : a+n ≤ M) (f : ℕ → ℕ) :
    ∑ u ∈ range n, f (a+u) = ∑ i ∈ range M, if a ≤ i ∧ i < a+n then f i else 0 := by
  have e : (range M).filter (fun i => a ≤ i ∧ i < a+n) = Ico a (a+n) := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [← sum_filter, e, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

private theorem blockSum_eq {p : SizeBlock} (hp : p.Fits) (x : ℕ → ℕ) (k : ℕ) :
    sizeBlockSum p x k =
      ∑ i ∈ range 432, ∑ j ∈ range 432, sizeBlockEntry p k i j*(x i*x j) := by
  obtain ⟨h₁,h₂,-⟩ := hp
  have e₁ := range_shift h₁ fun i => ∑ t ∈ range p.len,
    sizeDigit (p.rows.getD (i-p.i) 0) t k*x i*x (p.j+t)
  simp only [Nat.add_sub_cancel_left] at e₁
  rw [sizeBlockSum, e₁]
  refine sum_congr rfl fun i _ => ?_
  have e₂ := range_shift h₂ fun j => sizeDigit (p.rows.getD (i-p.i) 0) (j-p.j) k*x i*x j
  simp only [Nat.add_sub_cancel_left] at e₂
  unfold sizeBlockEntry
  split_ifs with h
  · rw [e₂]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · ring
    · rw [zero_mul]
  · simp

theorem sizeTotal_eq {l : List SizeBlock} (hl : ∀ p ∈ l, p.Fits) (x : ℕ → ℕ) (k : ℕ) :
    sizeTotal l x k = ∑ i ∈ range 432, ∑ j ∈ range 432, sizeEntry l k i j*(x i*x j) := by
  induction l with
  | nil => simp [sizeTotal, sizeEntry]
  | cons p l ih =>
    have e : sizeTotal (p :: l) x k = sizeBlockSum p x k + sizeTotal l x k := rfl
    rw [e, blockSum_eq (hl p (by simp)), ih fun p h => hl p (by simp [h]), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← add_mul]
    rfl

/-! ### Counting multiples -/

/-- The cell of the integer a at the scale q/211. -/
def sizeCell (q a : ℕ) : ℕ := (45576*a-1)/q

private theorem card_dvd (d : ℕ) {u v : ℕ} (h : u ≤ v) :
    ∑ a ∈ Ioc u v, (if d ∣ a then 1 else 0) = v/d - u/d := by
  have key (n : ℕ) : ∑ a ∈ Ioc 0 n, (if d ∣ a then 1 else 0) = n/d := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div, card_filter]
  have := sum_Ioc_consecutive (fun a => if d ∣ a then 1 else 0) (Nat.zero_le u) h
  rw [key, key] at this
  omega

private theorem cell_eq {q n a : ℕ} (h₁ : q*n/45576 < a)
    (h₂ : a ≤ q*(n+1)/45576) : sizeCell q a = n := by
  rw [Nat.div_lt_iff_lt_mul (by norm_num)] at h₁
  rw [Nat.le_div_iff_mul_le (by norm_num)] at h₂
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [mul_comm]; omega
  · rw [mul_comm (n+1)]; omega

/-- The sum of a function of the cell over the multiples of d. -/
theorem size_count (q d : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ∑ a ∈ Ioc 0 (q*n/45576), (if d ∣ a then f (sizeCell q a) else 0) =
      ∑ t ∈ range n, sizeCount q d t*f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : q*n/45576 ≤ q*(n+1)/45576 := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    rw [← sum_Ioc_consecutive _ (Nat.zero_le _) h, ih, sum_range_succ, sizeCount,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← card_dvd d h, sum_mul]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp ha
    rw [cell_eq h₁ h₂]
    split_ifs <;> simp

private theorem moebius (g : ℕ) : (if g.gcd 30 = 1 then 1 else 0) +
    ((if 2 ∣ g then 1 else 0) + (if 3 ∣ g then 1 else 0) +
      ((if 5 ∣ g then 1 else 0) + (if 30 ∣ g then 1 else 0))) =
    (if 1 ∣ g then 1 else 0) + (if 6 ∣ g then 1 else 0) +
      ((if 10 ∣ g then 1 else 0) + (if 15 ∣ g then 1 else 0)) := by
  have e (d : ℕ) (hd : d ∣ 30) : d ∣ g%30 ↔ d ∣ g := Nat.dvd_mod_iff hd
  have e₀ : (g%30).gcd 30 = g.gcd 30 := by rw [Nat.gcd_comm g, Nat.gcd_rec 30 g]
  have key : ∀ r < 30, (if r.gcd 30 = 1 then 1 else 0) +
      ((if 2 ∣ r then 1 else 0) + (if 3 ∣ r then 1 else 0) +
        ((if 5 ∣ r then 1 else 0) + (if 30 ∣ r then 1 else 0))) =
      (if 1 ∣ r then 1 else 0) + (if 6 ∣ r then 1 else 0) +
        ((if 10 ∣ r then 1 else 0) + (if 15 ∣ r then 1 else 0)) := by decide
  have h := key (g%30) (Nat.mod_lt _ (by norm_num))
  simp only [e₀, e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num), e 5 (by norm_num),
    e 6 (by norm_num), e 10 (by norm_num), e 15 (by norm_num), e 30 (by norm_num)] at h
  exact h

/-- The sum of the table over the pairs without a common factor 2, 3 or 5. -/
def sizeSum (l : List SizeBlock) (q k : ℕ) : ℕ :=
  ∑ p ∈ Ioc 0 (q*432/45576) ×ˢ Ioc 0 (q*432/45576),
    if (p.1.gcd p.2).gcd 30 = 1 then sizeEntry l k (sizeCell q p.1) (sizeCell q p.2) else 0

theorem sizeSum_eq {l : List SizeBlock} (hl : ∀ p ∈ l, p.Fits) (q k : ℕ) :
    sizeSum l q k + sizeMinus l q k = sizePlus l q k := by
  have key (d : ℕ) : sizeTotal l (sizeCount q d) k =
      ∑ p ∈ Ioc 0 (q*432/45576) ×ˢ Ioc 0 (q*432/45576), (if d ∣ p.1.gcd p.2 then 1 else 0)*
        sizeEntry l k (sizeCell q p.1) (sizeCell q p.2) := by
    have e₁ : sizeTotal l (sizeCount q d) k = ∑ i ∈ range 432, sizeCount q d i*
        ∑ b ∈ Ioc 0 (q*432/45576), if d ∣ b then sizeEntry l k i (sizeCell q b) else 0 := by
      rw [sizeTotal_eq hl]
      refine sum_congr rfl fun i _ => ?_
      rw [size_count, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [e₁, ← size_count q d fun i => ∑ b ∈ Ioc 0 (q*432/45576),
      if d ∣ b then sizeEntry l k i (sizeCell q b) else 0, sum_product]
    refine sum_congr rfl fun a _ => ?_
    dsimp only
    split_ifs with h
    · refine sum_congr rfl fun b _ => ?_
      simp only [Nat.dvd_gcd_iff, h, true_and, ite_mul, one_mul, zero_mul]
    · refine (sum_eq_zero fun b _ => ?_).symm
      rw [ite_eq_right fun h' => h (Nat.dvd_gcd_iff.mp h').1, zero_mul]
  unfold sizeSum sizeMinus sizePlus
  simp only [key, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have h := congrArg (· * sizeEntry l k (sizeCell q p.1) (sizeCell q p.2)) (moebius (p.1.gcd p.2))
  simp only [add_mul, ite_mul, one_mul, zero_mul] at h ⊢
  exact h

/-! ### The comparison with the kernel -/

/-- A bound for the number of mixed rectangles g ≤ r that meet the cell (i,j). -/
def sizeMult (r i j : ℕ) : ℕ := min r (if i = 0 then r else 863/(3*i)) - 864/(3*(j+1))

/-- The table bounds the excess of every column on all cells, times the number of rectangles. -/
def SizeTable (l : List SizeBlock) : Prop :=
  ∀ k c, mixColumns[k]? = some c → ∀ i < 432, ∀ j < 432, 432 < 3*(i+1)+(j+1) →
    sizeMult c.rects i j*mixCell c.table 216 i (i+1) j (j+1) ≤
      sizeEntry l k i j + sizeMult c.rects i j*c.floor

/-- One pair contributes at most its entry. -/
private theorem pair_bound {l : List SizeBlock} (hT : SizeTable l) {k : ℕ} {c : MixColumn}
    (hk : mixColumns[k]? = some c) {q : ℕ} (hq : 0 < q) {a b : ℕ}
    (ha : a ∈ Ioc 0 (q*432/45576)) (hb : b ∈ Ioc 0 (q*432/45576)) :
    (((range c.rects).filter fun g => (a,b) ∈ mixPairs ((q:ℝ)/211) (g+1)).card : ℝ)*
      mixExcess c (a/((q:ℝ)/211)) (b/((q:ℝ)/211)) ≤
        (if (a.gcd b).gcd 30 = 1 then
          sizeEntry l k (sizeCell q a) (sizeCell q b) else 0 : ℕ)/100000 := by
  have hc : c ∈ mixColumns := List.mem_of_getElem? hk
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  set S := (range c.rects).filter fun g => (a,b) ∈ mixPairs ((q:ℝ)/211) (g+1) with hS
  rcases S.eq_empty_or_nonempty with h0|⟨g₀,hg₀⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul]; positivity
  obtain ⟨ha0,ha1⟩ := mem_Ioc.mp ha
  obtain ⟨hb0,hb1⟩ := mem_Ioc.mp hb
  rw [Nat.le_div_iff_mul_le (by norm_num)] at ha1 hb1
  -- the cells
  obtain ⟨i,hi⟩ : ∃ i, i = sizeCell q a := ⟨_,rfl⟩
  obtain ⟨j,hj⟩ : ∃ j, j = sizeCell q b := ⟨_,rfl⟩
  have cell {a i : ℕ} (ha0 : 0 < a) (hi : i = sizeCell q a) :
      i*q < 45576*a ∧ 45576*a ≤ (i+1)*q := by
    have h₁ := Nat.div_mul_le_self (45576*a-1) q
    have h₂ := Nat.lt_div_mul_add (a := 45576*a-1) hq
    rw [show (45576*a-1)/q = i from hi.symm] at h₁ h₂
    rw [add_mul, one_mul]
    omega
  obtain ⟨i₁,i₂⟩ := cell ha0 hi
  obtain ⟨j₁,j₂⟩ := cell hb0 hj
  have hi432 : i < 432 := Nat.lt_of_mul_lt_mul_right (a := q) (by linarith)
  have hj432 : j < 432 := Nat.lt_of_mul_lt_mul_right (a := q) (by linarith)
  -- the rectangles
  have hmem {g : ℕ} (hg : g ∈ S) : a.Coprime b ∧ 211*(a*(3*(g+1))) ≤ 4*q ∧
      4*q < 211*(b*(3*(g+1))) ∧ 211*b < 2*q := by
    obtain ⟨_,h₂,h₃,h₄,h₅⟩ := mem_mixPairs.mp (mem_filter.mp hg).2
    dsimp only at h₂ h₃ h₄ h₅
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num)] at h₃
    rw [← mul_div_assoc, div_lt_iff₀ (by norm_num)] at h₄
    rw [← mul_div_assoc, lt_div_iff₀ (by norm_num)] at h₅
    refine ⟨h₂, ?_, ?_, ?_⟩
    · have : (211:ℝ)*(a*(3*(g+1))) ≤ 4*q := by push_cast at h₃; linarith
      exact_mod_cast this
    · have : (4:ℝ)*q < 211*(b*(3*(g+1))) := by push_cast at h₄; linarith
      exact_mod_cast this
    · have : (211:ℝ)*b < 2*q := by linarith
      exact_mod_cast this
  have hcard : S.card ≤ sizeMult c.rects i j := by
    have hsub : S ⊆ Ico (864/(3*(j+1))) (min c.rects (if i = 0 then c.rects else 863/(3*i))) := by
      intro g hg
      obtain ⟨-,h₁,h₂,-⟩ := hmem hg
      have hgr := mem_range.mp (mem_filter.mp hg).1
      have l₁ : 3*(g+1)*i < 864 := by
        refine Nat.lt_of_mul_lt_mul_right (a := q) ?_
        calc 3*(g+1)*i*q = 3*(g+1)*(i*q) := by ring
          _ < 3*(g+1)*(45576*a) := Nat.mul_lt_mul_of_pos_left i₁ (by omega)
          _ = 216*(211*(a*(3*(g+1)))) := by ring
          _ ≤ 216*(4*q) := Nat.mul_le_mul_left _ h₁
          _ = 864*q := by ring
      have l₂ : 864 < 3*(g+1)*(j+1) := by
        refine Nat.lt_of_mul_lt_mul_right (a := q) ?_
        calc 864*q = 216*(4*q) := by ring
          _ < 216*(211*(b*(3*(g+1)))) := Nat.mul_lt_mul_of_pos_left h₂ (by norm_num)
          _ = 3*(g+1)*(45576*b) := by ring
          _ ≤ 3*(g+1)*((j+1)*q) := Nat.mul_le_mul_left _ j₂
          _ = 3*(g+1)*(j+1)*q := by ring
      rw [mem_Ico]
      constructor
      · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]
        linarith
      · refine lt_min hgr ?_
        split_ifs with h0
        · exact hgr
        · rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
          have : (g+1)*(3*i) = 3*(g+1)*i := by ring
          omega
    refine (card_le_card hsub).trans ?_
    rw [Nat.card_Ico, sizeMult]
  obtain ⟨hco,g₁,g₂,g₃⟩ := hmem hg₀
  have hmult : 0 < sizeMult c.rects i j := (card_pos.mpr ⟨g₀,hg₀⟩).trans_le hcard
  rw [ite_eq_left (by rw [hco.gcd_eq_one, Nat.gcd_one_left]), ← hi, ← hj]
  by_cases hE : mixExcess c (a/((q:ℝ)/211)) (b/((q:ℝ)/211)) = 0
  · rw [hE, mul_zero]; positivity
  -- the bound on the cell
  have ha' : (0:ℝ) < a := by exact_mod_cast ha0
  have hb' : (0:ℝ) < b := by exact_mod_cast hb0
  have i₁' : (i:ℝ)*q ≤ 45576*a := by exact_mod_cast i₁.le
  have i₂' : 45576*(a:ℝ) ≤ (i+1)*q := by exact_mod_cast i₂
  have j₁' : (j:ℝ)*q ≤ 45576*b := by exact_mod_cast j₁.le
  have j₂' : 45576*(b:ℝ) ≤ (j+1)*q := by exact_mod_cast j₂
  have hrow : 432 < 3*(i+1)+(j+1) := by
    by_contra! h'
    refine hE (mixExcess_low (mixColumns_tables c hc) (by positivity) ?_)
    have : (3*(i+1)+(j+1) : ℝ) ≤ 432 := by exact_mod_cast h'
    rw [div_div_eq_mul_div, div_div_eq_mul_div, ← mul_div_assoc, ← add_div, div_le_iff₀ hq']
    nlinarith
  have hj0 : 0 < j := by
    by_contra! h'
    have h₀ : j = 0 := by omega
    have := (mixColumns_rects c hc).2.1
    rw [sizeMult, h₀] at hmult
    omega
  have hbound := hT k c hk i hi432 j hj432 hrow
  have hR : pairingR (tableProfile c.table) 1 1 (a/((q:ℝ)/211)) (b/((q:ℝ)/211)) ≤
      mixCell c.table 216 i (i+1) j (j+1)/100000 := by
    have g₁' : (211:ℝ)*(a*(3*(g₀+1))) ≤ 4*q := by exact_mod_cast g₁
    have g₃' : (211:ℝ)*b < 2*q := by exact_mod_cast g₃
    have hg0 : (0:ℝ) ≤ g₀ := Nat.cast_nonneg _
    refine mixCell_bound (mixColumns_tables c hc) (by norm_num) (by omega) hj0 (by omega) (by omega)
      (by positivity) ?_ ?_ ?_ ?_ ?_
    · rw [div_div_eq_mul_div, div_le_div_iff₀ (by norm_num) hq']; push_cast; linarith
    · rw [div_div_eq_mul_div, div_le_div_iff₀ hq' (by norm_num)]; push_cast; linarith
    · rw [div_div_eq_mul_div, div_le_div_iff₀ (by norm_num) hq']; push_cast; linarith
    · rw [div_div_eq_mul_div, div_le_div_iff₀ hq' (by norm_num)]; push_cast; linarith
    · rw [div_div_eq_mul_div, div_div_eq_mul_div, ← mul_div_assoc, ← add_div, div_le_iff₀ hq']
      have := mul_nonneg ha'.le hg0
      linarith
  have hpos : 0 < mixExcess c (a/((q:ℝ)/211)) (b/((q:ℝ)/211)) :=
    lt_of_le_of_ne (mixExcess_nonneg _ _ _) (Ne.symm hE)
  have hex : mixExcess c (a/((q:ℝ)/211)) (b/((q:ℝ)/211)) ≤
      (mixCell c.table 216 i (i+1) j (j+1) - c.floor)/100000 := by
    rw [mixExcess] at hpos ⊢
    rcases lt_max_iff.mp hpos with h|h
    · exact absurd h (lt_irrefl _)
    · rw [max_eq_right h.le, sub_div]; linarith
  have hbound' : (sizeMult c.rects i j : ℝ)*mixCell c.table 216 i (i+1) j (j+1) ≤
      sizeEntry l k i j + sizeMult c.rects i j*c.floor := by exact_mod_cast hbound
  calc (S.card:ℝ)*mixExcess c (a/((q:ℝ)/211)) (b/((q:ℝ)/211))
      ≤ sizeMult c.rects i j*mixExcess c (a/((q:ℝ)/211)) (b/((q:ℝ)/211)) := by gcongr
    _ ≤ sizeMult c.rects i j*((mixCell c.table 216 i (i+1) j (j+1) - c.floor)/100000) := by gcongr
    _ ≤ _ := by rw [← mul_div_assoc]; gcongr; linarith

/-- The coprime sum at N = q/211 is at most the sum of the table. -/
theorem mixCoprime_le_size {l : List SizeBlock} (hT : SizeTable l) {k : ℕ} {c : MixColumn}
    (hk : mixColumns[k]? = some c) {q : ℕ} (hq : 0 < q) :
    mixCoprime c ((q:ℝ)/211) ≤ sizeSum l q k/100000 := by
  set I := Ioc 0 (q*432/45576)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hsub (g : ℕ) : mixPairs ((q:ℝ)/211) (g+1) ⊆ I ×ˢ I := by
    rintro ⟨a,b⟩ hp
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := mem_mixPairs.mp hp
    dsimp only at h₁ h₂ h₃ h₄ h₅
    have hab : (a:ℝ) < b := lt_of_mul_lt_mul_right (h₃.trans_lt h₄) (by positivity)
    have hab' : a < b := by exact_mod_cast hab
    rw [← mul_div_assoc, lt_div_iff₀ (by norm_num)] at h₅
    have : b*211 < 2*q := by exact_mod_cast h₅
    simp only [I, mem_product, mem_Ioc, Nat.le_div_iff_mul_le (by norm_num : 0 < 45576)]
    omega
  have e : mixCoprime c ((q:ℝ)/211) = ∑ p ∈ I ×ˢ I,
      (((range c.rects).filter fun g => p ∈ mixPairs ((q:ℝ)/211) (g+1)).card : ℝ)*
        mixExcess c (p.1/((q:ℝ)/211)) (p.2/((q:ℝ)/211)) := by
    have e₁ (g : ℕ) : ∑ p ∈ mixPairs ((q:ℝ)/211) (g+1),
        mixExcess c (p.1/((q:ℝ)/211)) (p.2/((q:ℝ)/211)) = ∑ p ∈ I ×ˢ I,
          if p ∈ mixPairs ((q:ℝ)/211) (g+1) then
            mixExcess c (p.1/((q:ℝ)/211)) (p.2/((q:ℝ)/211)) else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub g)]
    rw [mixCoprime]
    simp only [e₁]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [e, sizeSum, Nat.cast_sum, sum_div]
  refine sum_le_sum fun p hp => ?_
  exact pair_bound hT hk hq (mem_product.mp hp).1 (mem_product.mp hp).2

/-- The conclusion of `mixed_small`, from the table and the evaluation at the size m. -/
theorem mixed_of_size {l : List SizeBlock} (hl : SizeFits l) (hT : SizeTable l) {m₀ n : ℕ}
    (h : sizeRange l m₀ n = true) (hn : m₀+n ≤ 2216) {m : ℕ} (hm : 0 < m) (h₁ : m₀ ≤ m)
    (h₂ : m < m₀+n) {c : MixColumn} (hc : c ∈ mixColumns) {N : ℝ} (hN : N = m/1.055) :
    mixCoprime c N/N^2 ≤ c.goal/100000 + 0.05/N := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hc
  have hk5 : k < 5 := by
    by_contra! h'
    rw [List.getElem?_eq_none (by simpa [mixColumns] using h')] at hk
    exact absurd hk (by simp)
  have hg : sizeGoal k = c.goal := by
    interval_cases k <;> (simp [mixColumns] at hk; subst hk; rfl)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have e : N = (200*m:ℕ)/211 := by rw [hN]; push_cast; field_simp; norm_num
  have hN0 : 0 < N := by rw [e]; positivity
  have hb := mixCoprime_le_size hT hk (q := 200*m) (by omega)
  rw [← e] at hb
  have hs := sizeRange_sound hl h hn h₁ h₂ k hk5
  have he := sizeSum_eq hl.2 (200*m) k
  have hf : 44521*sizeSum l (200*m) k ≤ 200*m*(c.goal*(200*m)+1055000) := by rw [← hg]; omega
  have hf' : (44521:ℝ)*sizeSum l (200*m) k ≤ 200*m*(c.goal*(200*m)+1055000) := by
    exact_mod_cast hf
  have e' : (200:ℝ)*m = 211*N := by rw [e]; push_cast; field_simp
  rw [e'] at hf'
  have hf'' : (sizeSum l (200*m) k : ℝ) ≤ c.goal*N^2 + 5000*N := by linarith
  rw [div_le_iff₀ (by positivity)]
  refine hb.trans ?_
  rw [show (c.goal/100000 + 0.05/N)*N^2 = (c.goal*N^2 + 5000*N)/100000 by field_simp; ring]
  gcongr

end LonelyRunner.Gain55
