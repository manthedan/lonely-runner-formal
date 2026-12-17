module

public import IntervalCubes.Definitions

/-! Dirichlet approximation, followed by a single pigeonhole argument.
The colour records a block, a residue class, and the parity of a corrected
integer numerator. Within one colour those numerators differ by less than two. -/

@[expose] public section

namespace IntervalCubes.Gap

open Finset

private lemma same_integer {p q : ℤ} (h : p % 2 = q % 2) (a : ℝ)
    (h₁ : (p : ℝ) - q = a) (h₂ : |a| < 2) : p = q := by
  rw [← h₁, abs_lt] at h₂
  have lo : -2 < p - q := by exact_mod_cast h₂.1
  have hi : p - q < 2 := by exact_mod_cast h₂.2
  omega

private lemma osc {r s w : ℝ} {i j : ℕ}
    (hr : 0 ≤ r ∧ r ≤ 1/3) (hs : 0 ≤ s ∧ s ≤ 1/3)
    (hw : |w| ≤ 1 / 100001) (hi : i < 100000) (hj : j < 100000) :
    |r - s + w * ((i : ℝ) - j)| < 2 := by
  have hi' : (i : ℝ) < 100000 := by exact_mod_cast hi
  have hj' : (j : ℝ) < 100000 := by exact_mod_cast hj
  have h : |(i : ℝ) - j| ≤ 100000 := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  apply lt_of_le_of_lt (abs_add_le ..)
  rw [abs_mul]
  have h' : |r - s| ≤ 1 / 3 := by rw [abs_le]; constructor <;> linarith
  have := mul_le_mul hw h (abs_nonneg _) (by norm_num)
  linarith

private lemma box_count {H b c : ℕ} (hH : 90000000000 ≤ H) (hb : b ≤ 100000)
    (hc : H ≤ 14000 * c) :
    (H / (b * 100000) + 1) * (b * 2) * 2 < c := by
  have ho := Nat.div_mul_le_self H (b * 100000)
  rw [← mul_assoc] at ho
  rw [← Nat.mul_assoc _ b, Nat.add_mul, one_mul]
  omega

/-- At least three of the graph points lie on the same short progression. -/
theorem block {T H : ℕ} {B : Finset ℕ} {β : ℝ} (f : ℕ → ℝ) (t : ℕ → ℤ)
    (hH : 90000000000 ≤ H) (hc : H ≤ 14000 * #B)
    (hB : ∀ m ∈ B, T < m + H ∧ m ≤ T ∧ 0 ≤ (f m - β) * m ∧
      (f m - β) * m ≤ 1/3 ∧ (t m : ℝ) = f m * m) :
    ∃ (R : Finset ℕ) (j : ℕ → ℕ) (a : ℤ) (b C : ℕ) (D : ℤ), R ⊆ B ∧
      2 < #R ∧ 0 < b ∧ b ≤ 100000 ∧ ∀ m ∈ R, j m < 100000 ∧
      m + b * j m = C ∧ f m * m + a * (j m : ℝ) = D := by
  obtain ⟨b,hb₀,hb,ha⟩ := Real.exists_nat_abs_mul_sub_round_le β
    (show 0 < 100000 by decide)
  let a : ℤ := round (↑b * β)
  have haa : |(a : ℝ) - b * β| ≤ 1 / 100001 := by
    rw [abs_sub_comm]
    norm_num at ha
    exact ha
  let j (m : ℕ) := (T - m) / b % 100000
  let g (m : ℕ) := t m + a * (j m : ℤ)
  let code (m : ℕ) := ((T-m) / (b * 100000), (T-m) % b, g m % 2)
  let S := range (H / (b * 100000) + 1) ×ˢ range b ×ˢ Ico (0 : ℤ) 2
  have hcode : ∀ m ∈ B, code m ∈ S := by
    intro m hm
    have h := (hB m hm).1
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (show T - m ≤ H by omega))), mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ hb₀), mem_Ico.mpr ⟨Int.emod_nonneg _ (by decide : (2:ℤ) ≠ 0), Int.emod_lt_of_pos _ (by decide : (0:ℤ) < 2)⟩⟩⟩
  have hs : #S * 2 < #B := by
    simpa [S] using box_count hH hb hc
  obtain ⟨y,_,hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hcode hs
  let R := B.filter fun m => code m = y
  have hR : R ⊆ B := filter_subset ..
  obtain ⟨n,hn⟩ := card_pos.mp (show 0 < #R from lt_trans (by decide) hy)
  have hj (m : ℕ) : j m < 100000 := Nat.mod_lt _ (by decide)
  have eq (m : ℕ) (hm : m ∈ R) : m + b * j m +
      ((T-m) % b + b * (100000 * ((T-m) / (b * 100000)))) = T := by
    have hmT := (hB m (hR hm)).2.1
    rw [← Nat.div_div_eq_div_mul, show m + b * j m +
        ((T-m) % b + b * (100000 * ((T-m) / b / 100000))) =
        m + ((T-m) % b + b * (j m + 100000 * ((T-m) / b / 100000))) by ring]
    unfold j
    rw [Nat.mod_add_div,Nat.mod_add_div]
    omega
  refine ⟨R,j,a,b,n + b * j n,g n,hR,hy,hb₀,hb,?_⟩
  intro m hm
  have e : code m = code n := (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
  simp only [code, Prod.mk.injEq] at e
  have em : m + b * j m = n + b * j n := by
    have h := eq m hm
    rw [e.1, e.2.1] at h
    exact Nat.add_right_cancel (h.trans (eq n hn).symm)
  have em' : (m : ℝ) + b * (j m : ℝ) = n + b * (j n : ℝ) := by exact_mod_cast em
  obtain ⟨_,_,hl,hu,he⟩ := hB m (hR hm)
  obtain ⟨_,_,hl',hu',he'⟩ := hB n (hR hn)
  have eg : g m = g n := by
    apply same_integer e.2.2 _ _ (osc ⟨hl,hu⟩ ⟨hl',hu'⟩ haa (hj m) (hj n))
    unfold g
    push_cast
    rw [he,he']
    linear_combination β * em'
  refine ⟨hj m, em, ?_⟩
  rw [← eg, ← he]
  simp [g]

end IntervalCubes.Gap
