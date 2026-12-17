module

public import Gain55.ScalarLocalData
public import Gain55.ScalarLocalRow

@[expose] public section

/-!
Kernel checks of the generated tables: the exponentials, the data of each block, and the fact that
the blocks contain every prime from 61 to 2048. At the end the complete test of one row.
-/

noncomputable section
namespace LonelyRunner.Gain55.ScalarLocal

/-! ### The exponentials -/

private theorem exps_check : ∀ i < 128,
    10^144*27182818286^i ≤ (digitE (pack exps) i)^16*10^(10*i) := by decide +kernel

/-- The table of exponentials is correct, by e < 2.7182818286. -/
theorem exps_ok : ExpOK (pack exps) := by
  intro i hi
  have h := exps_check i hi
  generalize digitE (pack exps) i = e at h ⊢
  have h' : (10:ℝ)^144*27182818286^i ≤ (e:ℝ)^16*10^(10*i) := by exact_mod_cast h
  refine le_of_pow_le_pow_left₀ (n := 16) (by norm_num) (Nat.cast_nonneg e) ?_
  have h₁ : Real.exp (i/16)^16 = Real.exp 1^i := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h₂ : Real.exp 1^i ≤ (2.7182818286:ℝ)^i :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le i
  have h₃ : (2.7182818286:ℝ)^i = 27182818286^i/10^(10*i) := by
    rw [pow_mul, ← div_pow]; norm_num
  rw [h₃, le_div_iff₀ (by positivity)] at h₂
  rw [mul_pow, h₁]
  refine le_of_mul_le_mul_right (a := (10:ℝ)^(10*i)) ?_ (by positivity)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₂
    (show (0:ℝ) ≤ 10^144 by positivity)).trans h')
  norm_num
  ring

/-! ### The blocks -/

private instance decTilts (J : ℕ) : ∀ i m, Decidable (Tilts J i m)
  | i, [] => inferInstanceAs (Decidable (i+45 < J))
  | i, t::m => @instDecidableAnd _ _ (inferInstanceAs (Decidable (i < t.1))) (decTilts J t.1 m)

/-- The integer conditions on a block. -/
private def BlockTest (X : ℕ) (b : Block) : Prop :=
  (b.P = b.p*1000000000 ∧ 53 ≤ b.p ∧ 0 < b.q ∧ 65 < b.J ∧ b.J < 128) ∧
  (∀ q ∈ b.ps, b.p ≤ q ∧ q ≤ b.q) ∧ b.ps.length ≤ b.n ∧
  b.q^1024 ≤ 2^(b.lg*10240/6931471808) ∧
  58600000*b.p+1000000000 ≤ b.e1*b.p ∧
  (1136*b.p+10000)*(5*b.p)*100000+(b.e2+110000000)*(4*b.p) ≤
    (b.e2+110000000)*(4*b.p*b.p)+(1136*b.p+10000)*400000 ∧
  (b.i0 < 128 ∧ digitE X b.i0 ≤ b.f0) ∧ (∀ t ∈ b.pre, t.1 < 128 ∧ digitE X t.1 ≤ t.2) ∧
  Tilts b.J b.i0 b.pre

private instance (X : ℕ) (b : Block) : Decidable (BlockTest X b) := by
  unfold BlockTest; infer_instance

private theorem table_check : ∀ b ∈ table, BlockTest (pack exps) b := by decide +kernel

private theorem blockOK_of_test {X : ℕ} (hX : ExpOK X) {b : Block} (h : BlockTest X b) :
    BlockOK b := by
  obtain ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, h₁, h₂, h₃, h₄, h₅, ⟨h₆, h₆'⟩, h₇, h₈⟩ := h
  have hp : (53:ℝ) ≤ b.p := by exact_mod_cast a₂
  have hp0 : (0:ℝ) < b.p := by linarith
  have hp1 : (0:ℝ) < (b.p:ℝ)-1 := by linarith
  refine ⟨a₁, a₂, h₁, h₂, ?_, ?_, ?_, ?_, ?_, h₈, a₄, a₅⟩
  · have h := rows_log_le (x := b.q) (by exact_mod_cast a₃) (by norm_num : 0 < 1024)
      (by exact_mod_cast h₃)
    refine h.trans ?_
    have h' := Nat.div_mul_le_self (b.lg*10240) 6931471808
    generalize b.lg*10240/6931471808 = k at h' ⊢
    have h' : (k:ℝ)*6931471808 ≤ b.lg*10240 := by exact_mod_cast h'
    push_cast
    linarith
  · have h₄' : (58600000:ℝ)*b.p+1000000000 ≤ b.e1*b.p := by exact_mod_cast h₄
    have e : (0.1136+1/(b.p:ℝ))-0.055 = (58600000*b.p+1000000000)/b.p/1000000000 := by
      field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hp0).2 h₄') (by norm_num)
  · have h₅' : (1136*(b.p:ℝ)+10000)*(5*b.p)*100000+(b.e2+110000000)*(4*b.p) ≤
        (b.e2+110000000)*(4*b.p*b.p)+(1136*b.p+10000)*400000 := by exact_mod_cast h₅
    have e : (0.1136+1/(b.p:ℝ))-2*0.055+b.p/(4*((b.p:ℝ)-1))*(0.1136+1/b.p) =
        ((1136*b.p+10000)*(5*b.p-4)*100000/(4*b.p*(b.p-1))-110000000)/1000000000 := by
      field_simp; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  · exact (hX _ h₆).trans (by exact_mod_cast h₆')
  · exact fun t ht => (hX _ (h₇ t ht).1).trans (by exact_mod_cast (h₇ t ht).2)

/-- n is at most 59, or has a divisor up to 43, or lies in the table. -/
private def primeTest (n : ℕ) : Bool :=
  Nat.ble n 59 || [2,3,5,7,11,13,17,19,23,29,31,37,41,43].any (fun d => Nat.beq (Nat.mod n d) 0) ||
    table.any fun b => Nat.ble b.p n && Nat.ble n b.q && b.ps.any (Nat.beq n)

private theorem prime_check : (List.range 2049).all primeTest = true := by decide +kernel

/-- The table of blocks is correct and contains every prime from 61 to 2048. -/
theorem table_ok : TableOK table := by
  refine ⟨fun b hb => blockOK_of_test exps_ok (table_check b hb), fun p hp h₁ h₂ => ?_⟩
  have h := List.all_eq_true.1 prime_check p (List.mem_range.2 (by omega))
  rw [primeTest, Bool.or_eq_true, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h
  · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
  · obtain ⟨d, hd, h⟩ := List.any_eq_true.1 h
    have hd' : ∀ d ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43], 1 < d ∧ d < 59 := by decide
    have := hd' d hd
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)) with h | h <;>
      omega
  · obtain ⟨b, hb, h⟩ := List.any_eq_true.1 h
    obtain ⟨q, hq, h⟩ := List.any_eq_true.1 (Bool.and_eq_true _ _ ▸ h).2
    exact ⟨b, hb, Nat.eq_of_beq_eq_true h ▸ hq⟩

/-! ### The rows -/

/-- The proposed bound on 10⁹γ and the steps of a row. -/
def hint (r : BoxRow) : ℕ × List Step := hints.getD (r.line-1) (0, [])

/-- All conditions on a row: some signs, the bound on γ and the integer comparison. -/
def RowTest (r : BoxRow) : Prop := ¬ r.Excluded → (59 ≤ r.Ps ∧ 0 < r.sLo ∧ 0 < r.cert.1) ∧
  r.gamQ ≤ (hint r).1/1000000000 ∧ (hint r).2 ≠ [] ∧
  rowE (pack exps) table r (hint r).1 (hint r).2 = true

instance (r : BoxRow) : Decidable (RowTest r) := by unfold RowTest; infer_instance

/-- A row that passes the test satisfies the second half of the comparison. -/
theorem localOK_of_test {r : BoxRow} (hr : r ∈ boxRows) (he : ¬ r.Excluded) (h : RowTest r) :
    r.LocalOK := by
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ := h he
  refine localOK_of_rowE hr exps_ok table_ok ?_ h₁ h₃ h₂ h₅ h₆
  have h : (r.gamQ:ℝ) ≤ (((hint r).1/1000000000 : ℚ):ℝ) := Rat.cast_le.2 h₄
  rw [BoxRow.gam_eq hr]
  push_cast at h
  exact h

end LonelyRunner.Gain55.ScalarLocal
