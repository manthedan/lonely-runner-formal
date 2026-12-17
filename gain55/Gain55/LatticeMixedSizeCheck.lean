module

public import Gain55.LatticeMixedSizeCount
public import Gain55.LatticeMixedMeshAux

@[expose] public section

/-!
A kernel evaluation that proves `SizeTable`: for each cell of the mesh 1/216 the entry of the table
is compared with the bound of the mixed mean on the cell, times the number of rectangles.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-! ### Definitions -/

/-- b or c, where the kernel evaluates b first. -/
def sizeOr (b c : Bool) : Bool := Bool.rec (motive := fun _ => Bool) c true b

/-- An upper bound for the mean on the cell [i/216,X/216] × [j/216,Y/216]. -/
def sizeBound (B h i X j Y : ℕ) : ℕ :=
  Nat.succ (Nat.div (Nat.mul (Nat.add (mixFastTerm B h i X j Y 432) (mixFastTerm B h i X j Y 864))
    216) j)

/-- The comparison of n times the excess v/n - f with the field k of the entry e. -/
def sizeFieldLe (n v e k f : ℕ) : Bool :=
  Nat.ble v (Nat.add (Nat.land (Nat.shiftRight e (Nat.mul 16 k)) 65535) (Nat.mul n f))

/-- The five comparisons of a cell. Here r₇, r₄ bound the rectangles by the abscissa. -/
def sizeCellTest (r₇ r₄ i X j₀ L R j : ℕ) : Bool :=
  sizeForce (Nat.succ j) fun Y => sizeOr (Nat.ble (Nat.add (Nat.mul 3 X) Y) 432) <|
  sizeForce (Nat.div 864 (Nat.mul 3 Y)) fun b => sizeForce (Nat.sub r₇ b) fun n =>
  sizeOr (Nat.ble n 0) <|
  sizeForce (mixIf (sizeAnd (Nat.ble j₀ j) (Nat.ble Y (Nat.add j₀ L)))
    (Nat.land (Nat.shiftRight R (Nat.mul 80 (Nat.sub j j₀))) 1208925819614629174706175) 0) fun e =>
  sizeAnd (sizeForce (Nat.mul n (sizeBound mixPackMain 8 i X j Y)) fun v =>
    sizeAnd (sizeFieldLe n v e 0 55000) (sizeAnd (sizeFieldLe n v e 1 60000)
      (sizeAnd (sizeFieldLe n v e 2 65000) (sizeFieldLe n v e 3 70000)))) <|
  sizeForce (Nat.sub r₄ b) fun n => sizeOr (Nat.ble n 0) <|
    sizeForce (Nat.mul n (sizeBound mixPackAux 4 i X j Y)) fun v => sizeFieldLe n v e 4 58000

/-- The row i of the table, given by its first cell, its length and its number. -/
def sizeFind (l : List SizeBlock) (i : ℕ) (K : ℕ → ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (K 0 0 0) (fun p _ ih => Bool.rec (motive := fun _ => Bool) ih
    (K p.j p.len (p.rows.getD (i-p.i) 0))
    (sizeAnd (Nat.ble p.i i) (Nat.ble (Nat.succ i) (Nat.add p.i p.rows.length)))) l

/-- The comparisons of the row i. -/
def sizeRowTest (l : List SizeBlock) (i : ℕ) : Bool :=
  sizeForce (min 7 (if i = 0 then 7 else 863/(3*i))) fun r₇ =>
  sizeForce (min 4 (if i = 0 then 4 else 863/(3*i))) fun r₄ => sizeForce (Nat.succ i) fun X =>
  sizeFind l i fun j₀ L R => sizeForce R fun R => Nat.rec (motive := fun _ => Bool) true
    (fun j ih => sizeAnd (sizeCellTest r₇ r₄ i X j₀ L R j) ih) 432

/-- The comparisons of the n rows from a on. -/
def sizeRowsTest (l : List SizeBlock) (a n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun t ih =>
    sizeAnd (sizeForce (Nat.add a t) fun i => sizeRowTest l i) ih) n

/-! ### Meaning -/

private theorem sizeOr_eq (b c : Bool) : sizeOr b c = (b || c) := by cases b <;> rfl

private theorem ble_iff (m n : ℕ) : Nat.ble m n = true ↔ m ≤ n := by rw [Nat.ble_eq]

private theorem and_rec {f : ℕ → Bool} {n : ℕ} (h : Nat.rec (motive := fun _ => Bool) true
    (fun t ih => sizeAnd (f t) ih) n = true) : ∀ t < n, f t = true := by
  induction n with
  | zero => intro t ht; omega
  | succ n ih =>
    have h' : sizeAnd (f n) (Nat.rec (motive := fun _ => Bool) true
      (fun t ih => sizeAnd (f t) ih) n) = true := h
    rw [sizeAnd_eq, Bool.and_eq_true] at h'
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h₁|rfl
    · exact ih h'.2 t h₁
    · exact h'.1

private theorem find_sound {l : List SizeBlock} {i : ℕ} {K : ℕ → ℕ → ℕ → Bool}
    (h : sizeFind l i K = true) : ∃ j₀ L R, K j₀ L R = true ∧ ∀ k j,
      (if j₀ ≤ j ∧ j < j₀+L then sizeDigit R (j-j₀) k else 0) ≤ sizeEntry l k i j := by
  induction l with
  | nil => exact ⟨0,0,0,h,fun k j => by simp⟩
  | cons p l ih =>
    have e (k j : ℕ) : sizeEntry (p :: l) k i j = sizeBlockEntry p k i j + sizeEntry l k i j := rfl
    have h' : Bool.rec (motive := fun _ => Bool) (sizeFind l i K)
        (K p.j p.len (p.rows.getD (i-p.i) 0))
        (sizeAnd (Nat.ble p.i i) (Nat.ble (Nat.succ i) (Nat.add p.i p.rows.length))) = true := h
    cases hb : sizeAnd (Nat.ble p.i i) (Nat.ble (Nat.succ i) (Nat.add p.i p.rows.length)) with
    | false =>
      rw [hb] at h'
      obtain ⟨j₀,L,R,h₁,h₂⟩ := ih h'
      exact ⟨j₀,L,R,h₁,fun k j => (h₂ k j).trans (by rw [e]; omega)⟩
    | true =>
      rw [hb] at h'
      rw [sizeAnd_eq, Bool.and_eq_true, ble_iff, ble_iff] at hb
      refine ⟨_,_,_,h',fun k j => ?_⟩
      rw [e, sizeBlockEntry, ite_eq_left (⟨hb.1,hb.2⟩ : p.i ≤ i ∧ i < p.i+p.rows.length)]
      omega

private theorem bound_ge {a : List ℕ} {B h : ℕ} (hB : MixTable a ∧ MixPacked a B h) (i : ℕ) {j : ℕ}
    (hj : 0 < j) : mixCell a 216 i (i+1) j (j+1) ≤ sizeBound B h i (i+1) j (j+1) := by
  have h₁ := mixFastTerm_ge hB.1 hB.2 (x := i) (y := j) (Y := j+1) (d := 432) (Nat.succ_pos i)
  have h₂ := mixFastTerm_ge hB.1 hB.2 (x := i) (y := j) (Y := j+1) (d := 864) (Nat.succ_pos i)
  refine mixUp_le hj ?_
  calc (mixCellTerm a i (i+1) j (j+1) 432 + mixCellTerm a i (i+1) j (j+1) 864)*216
      ≤ (mixFastTerm B h i (i+1) j (j+1) 432 + mixFastTerm B h i (i+1) j (j+1) 864)*216 := by gcongr
    _ ≤ _ := (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hj).le

private theorem land_mask (x n : ℕ) {M : ℕ} (h : M = 2^n-1) : Nat.land x M = x % 2^n := by
  subst h; exact Nat.and_two_pow_sub_one_eq_mod x n

private theorem shift_right (x n : ℕ) : Nat.shiftRight x n = x/2^n := Nat.shiftRight_eq_div_pow x n

private theorem field_sound {n e k f w c : ℕ} (h : sizeFieldLe n (Nat.mul n w) e k f = true)
    (hc : c ≤ w) : n*c ≤ e/2^(16*k) % 65536 + n*f := by
  rw [sizeFieldLe, ble_iff, land_mask _ 16 (by norm_num), shift_right] at h
  exact (Nat.mul_le_mul_left n hc).trans h

private theorem cell_sound {r₇ r₄ i j₀ L R j : ℕ}
    (h : sizeCellTest r₇ r₄ i (i+1) j₀ L R j = true) (hj : 0 < j) (hrow : 432 < 3*(i+1)+(j+1))
    (hr : r₄ ≤ r₇) : ∀ k c, mixColumns[k]? = some c →
      ((if c.rects = 7 then r₇ else r₄) - 864/(3*(j+1)))*mixCell c.table 216 i (i+1) j (j+1) ≤
        (if j₀ ≤ j ∧ j < j₀+L then sizeDigit R (j-j₀) k else 0) +
          ((if c.rects = 7 then r₇ else r₄) - 864/(3*(j+1)))*c.floor := by
  have hm := bound_ge mixPack_main i hj
  have ha := bound_ge mixPack_aux i hj
  simp only [sizeCellTest, sizeForce_eq, sizeOr_eq, sizeAnd_eq, mixIf_eq, Bool.or_eq_true,
    Bool.and_eq_true, ble_iff, land_mask _ 80 (M := 1208925819614629174706175) (by norm_num),
    shift_right] at h
  have he : ∀ k, (if j₀ ≤ j ∧ j < j₀+L then sizeDigit R (j-j₀) k else 0) =
      (if j₀ ≤ j ∧ Nat.succ j ≤ Nat.add j₀ L then R/2^(Nat.mul 80 (j-j₀)) % 2^80 else 0)/
        2^(16*k) % 65536 := by
    intro k
    have : (j₀ ≤ j ∧ Nat.succ j ≤ Nat.add j₀ L) ↔ (j₀ ≤ j ∧ j < j₀+L) := Iff.rfl
    simp only [this]
    split_ifs
    · rfl
    · rw [Nat.zero_div, Nat.zero_mod]
  simp only [he]
  generalize (if j₀ ≤ j ∧ Nat.succ j ≤ Nat.add j₀ L then
    R/2^(Nat.mul 80 (j-j₀)) % 2^80 else 0) = e at h ⊢
  have h := h.resolve_left (not_le.mpr hrow)
  rcases h with h|⟨⟨h₀,h₁,h₂,h₃⟩,h₄⟩
  · have h₀ : r₇ - 864/(3*(j+1)) = 0 := Nat.le_zero.mp h
    intro k c _
    have : (if c.rects = 7 then r₇ else r₄) - 864/(3*(j+1)) = 0 := by split_ifs <;> omega
    rw [this]; omega
  · intro k c hk
    have hk5 : k < 5 := by
      by_contra! h'
      rw [List.getElem?_eq_none (by simpa [mixColumns] using h')] at hk
      exact absurd hk (by simp)
    interval_cases k <;> (simp [mixColumns] at hk; subst hk)
    · exact field_sound h₀ hm
    · exact field_sound h₁ hm
    · exact field_sound h₂ hm
    · exact field_sound h₃ hm
    · rcases h₄ with h₄|h₄
      · have h₀ : r₄ - 864/(3*(j+1)) = 0 := Nat.le_zero.mp h₄
        simp [h₀]
      · exact field_sound h₄ ha

/-- The comparisons of all rows give the property of the table used for the sizes. -/
theorem sizeTable_of_rows {l : List SizeBlock}
    (h : ∀ i < 288, ∃ a n, a ≤ i ∧ i < a+n ∧ sizeRowsTest l a n = true) : SizeTable l := by
  intro k c hk i _ j hj hrow
  have hc := mixColumns_rects c (List.mem_of_getElem? hk)
  have hr : c.rects = 7 ∨ c.rects = 4 := by
    revert c; intro c hk _
    have hc := List.mem_of_getElem? hk
    simp only [mixColumns, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp
  by_cases hi : 288 ≤ i
  · have : 863/(3*i) = 0 := Nat.div_eq_of_lt (by omega)
    have : sizeMult c.rects i j = 0 := by
      rw [sizeMult, ite_eq_right (by omega), this, Nat.min_zero, Nat.zero_sub]
    rw [this]; omega
  by_cases hj0 : j = 0
  · have : sizeMult c.rects i j = 0 := by
      rw [sizeMult, hj0]; rcases hr with hr|hr <;> rw [hr] <;> omega
    rw [this]; omega
  obtain ⟨a,n,ha,hn,h⟩ := h i (by omega)
  have h₁ := and_rec h (i-a) (by omega)
  rw [sizeForce_eq, show Nat.add a (i-a) = i from Nat.add_sub_cancel' ha, sizeRowTest] at h₁
  simp only [sizeForce_eq] at h₁
  obtain ⟨j₀,L,R,h₂,h₃⟩ := find_sound h₁
  have h₄ := cell_sound (and_rec (n := 432) h₂ j hj) (by omega) hrow (by split_ifs <;> omega) k c hk
  refine le_trans (le_trans (le_of_eq ?_) (h₄.trans (Nat.add_le_add_right (h₃ k j) _)))
    (le_of_eq ?_)
  · rcases hr with hr|hr <;> simp [hr, sizeMult]
  · rcases hr with hr|hr <;> simp [hr, sizeMult]

end LonelyRunner.Gain55
