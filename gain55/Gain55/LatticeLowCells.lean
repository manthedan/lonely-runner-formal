module

public import Gain55.LatticeLowFinite

@[expose] public section

/-!
"Bounding the kernels on rectangles" in Section 10, for the low pairs. The integers of
`cellBound` and `cellKernel` bound the rows of (3) and K⁺ on a rectangle that may be clipped at
the axes. On a rectangle away from the axes the top term of (3) is largest at (x₀,y₁), the
profile subtracted is smallest at (x₁,y₁) and the linear term is smallest at (x₀,y₀).
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

variable {x X y Y q : ℕ} {a b : ℝ}

private theorem cell_top (hx : 0 < x) (hq : 0 < q) (ha : (x:ℝ) ≤ a) (hb' : b ≤ Y)
    (j : ℕ) : 100000*auxF ((2*((j:ℝ)+1)+b/q-a/q)/(a/q)) ≤
      upDiv (lowVal x (2*q*(j+1)+Y-x)) x := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ha' := hx'.trans_le ha
  refine le_trans ?_ (low_le_upDiv _ hx)
  rw [lowVal_sub hx, mul_left_comm, mul_div_cancel_left₀ _ hx'.ne']
  refine mul_le_mul_of_nonneg_left (auxF_pairing.mono ?_) (by norm_num)
  have e₁ : (2*((j:ℝ)+1)+b/q-a/q)/(a/q) = (2*q*(j+1)+b)/a - 1 := by field_simp
  have e₂ : (((2*q*(j+1)+Y : ℕ):ℝ)-x)/x = (2*q*(j+1)+Y)/x - 1 := by push_cast; field_simp
  rw [e₁, e₂]
  gcongr

private theorem cell_bot (hq : 0 < q) (ha : 0 < a) (ha' : a ≤ X) (hb' : b ≤ Y) (j : ℕ) :
    ((lowVal X (2*q*(j+1)-(X+Y))/X : ℕ):ℝ) ≤
      100000*auxF ((2*((j:ℝ)+1)-b/q-a/q)/(a/q)) := by
  have hX' := ha.trans_le ha'
  have hX : 0 < X := by exact_mod_cast hX'
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  refine Nat.cast_div_le.trans ?_
  rw [lowVal_sub hX, mul_left_comm, mul_div_cancel_left₀ _ hX'.ne']
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have e₁ : (2*((j:ℝ)+1)-b/q-a/q)/(a/q) = (2*q*(j+1)-b)/a - 1 := by field_simp
  have e₂ : (((2*q*(j+1) : ℕ):ℝ)-(X+Y : ℕ))/X = (2*q*(j+1)-Y)/X - 1 := by
    push_cast; field_simp; ring
  rw [e₁, e₂]
  rcases le_or_gt ((2*q*((j:ℝ)+1)-Y)/X - 1) 0 with h|h
  · rw [auxF_pairing.left _ h]; exact (auxF_pairing.range _).1
  · have h' : 0 < 2*q*((j:ℝ)+1)-Y := (div_pos_iff_of_pos_right hX').mp (by linarith)
    refine auxF_pairing.mono (sub_le_sub_right ?_ 1)
    exact div_le_div₀ (by linarith) (by linarith) ha ha'

private theorem cell_linear (hx : 0 < x) (hq : 0 < q) (ha : (x:ℝ) ≤ a) (hb : (y:ℝ) ≤ b)
    (hy : y ≤ 2*q) (j : ℕ) : ((100000*(x+y-2*q*(j+1))/x : ℕ):ℝ) ≤
      100000*max 0 (1*(a/q+b/q-2*((j:ℝ)+1))/(1*(a/q))) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ha' := hx'.trans_le ha
  refine Nat.cast_div_le.trans ?_
  rw [Nat.cast_mul, low_cast_sub, Nat.cast_ofNat, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← max_div_div_right hx'.le, zero_div]
  refine max_le_max le_rfl ?_
  have e₁ : 1*(a/q+b/q-2*((j:ℝ)+1))/(1*(a/q)) = 1 - (2*q*(j+1)-b)/a := by field_simp; ring
  have e₂ : (((x+y : ℕ):ℝ)-(2*q*(j+1) : ℕ))/x = 1 - (2*q*(j+1)-y)/x := by
    push_cast; field_simp; ring
  rw [e₁, e₂]
  have h : (y:ℝ) ≤ 2*q*(j+1) := by
    have : y ≤ 2*q*(j+1) := hy.trans (Nat.le_mul_of_pos_right _ j.succ_pos)
    exact_mod_cast this
  exact sub_le_sub_left (div_le_div₀ (by linarith) (by linarith) hx' ha) 1

private theorem cell_steps (hq : 0 < q) (ha' : a ≤ X) (hb' : b ≤ Y) :
    3*(a/q) + b/q ≤ 2*((((3*X+Y)/(2*q) : ℕ):ℝ)+1) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h := Nat.lt_div_mul_add (a := 3*X+Y) (b := 2*q) (by omega)
  have : (3:ℝ)*X+Y ≤ ((3*X+Y)/(2*q) : ℕ)*(2*q) + 2*q := by exact_mod_cast h.le
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ hq']
  linarith

/-- The passage from bounds on the terms to the bound on the row. -/
private theorem cell_sum {h : ℕ → ℝ} {t : ℕ → ℕ} {M : ℕ} (hy : 0 < y) (hq : 0 < q) (ha : 0 < a)
    (hb : (y:ℝ) ≤ b) (hh : ∀ j, 100000*h j ≤ t j) :
    100000*((∑ j ∈ range M, a/q * h j)/((a/q)*(b/q))) ≤
      upDiv (((List.range M).map t).sum * q) y := by
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hb' := hy'.trans_le hb
  refine le_trans ?_ (low_le_upDiv _ hy)
  rw [← mul_sum, mul_div_mul_left _ _ (div_pos ha hq').ne', low_sum_range]
  have h₁ : 100000*∑ j ∈ range M, h j ≤ ((∑ j ∈ range M, t j : ℕ):ℝ) := by
    rw [mul_sum, Nat.cast_sum]
    exact sum_le_sum fun j _ => hh j
  calc _ = 100000*(∑ j ∈ range M, h j)*q/b := by field_simp
    _ ≤ ((∑ j ∈ range M, t j : ℕ):ℝ)*q/b := by gcongr
    _ ≤ ((∑ j ∈ range M, t j : ℕ):ℝ)*q/y := by gcongr
    _ = _ := by push_cast; rfl

/-- `cellBound` bounds the row R on a rectangle away from the axes. -/
theorem cellBound_le (hx : 0 < x) (hy : 0 < y) (hq : 0 < q) (hy2 : y ≤ 2*q)
    (ha : a ∈ Set.Icc (x:ℝ) X) (hb : b ∈ Set.Icc (y:ℝ) Y) :
    100000*pairingR auxF 1 1 (a/q) (b/q) ≤ cellBound x X y Y q false := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ha0 : 0 < a := lt_of_lt_of_le (by exact_mod_cast hx) ha.1
  rw [pairingR_eq_sum auxF_pairing (div_pos ha0 hq') (cell_steps hq ha.2 hb.2)]
  refine cell_sum hy hq ha0 hb.1 fun j => ?_
  rw [low_cast_sub, mul_max_of_nonneg _ _ (by norm_num), mul_zero, mul_sub]
  refine max_le_max le_rfl (sub_le_sub (cell_top hx hq ha.1 hb.2 j) ?_)
  have h := cell_linear (j := j) hx hq ha.1 hb.1 hy2
  have h' := cell_bot (j := j) hq ha0 ha.2 hb.2
  rw [Nat.cast_max]
  refine max_le (h'.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))) ?_
  refine h.trans (mul_le_mul_of_nonneg_left (max_le ?_ (le_max_right _ _)) (by norm_num))
  exact (auxF_pairing.range _).1.trans (le_max_left _ _)

/-- The same for the row R⁺ without the linear term. -/
theorem cellBoundPlus_le (hx : 0 < x) (hy : 0 < y) (hq : 0 < q)
    (ha : a ∈ Set.Icc (x:ℝ) X) (hb : b ∈ Set.Icc (y:ℝ) Y) :
    100000*pairingRPlus auxF (a/q) (b/q) ≤ cellBound x X y Y q true := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ha0 : 0 < a := lt_of_lt_of_le (by exact_mod_cast hx) ha.1
  rw [pairingRPlus_eq_sum auxF_pairing (div_pos ha0 hq') (cell_steps hq ha.2 hb.2)]
  refine cell_sum hy hq ha0 hb.1 fun j => ?_
  rw [low_cast_sub, mul_max_of_nonneg _ _ (by norm_num), mul_zero, mul_sub]
  refine max_le_max le_rfl (sub_le_sub (cell_top hx hq ha.1 hb.2 j) ?_)
  have h' := cell_bot (j := j) hq ha0 ha.2 hb.2
  rwa [ite_eq_left rfl, max_eq_left (Nat.zero_le _)]

/-- `cellKernel` bounds K⁺ on a rectangle. The cap 1.001 of (7) is used near the axes. -/
theorem cellKernel_le (hcap : ∀ x y, 0 < x → x ≤ y → kernelKPlus auxF x y ≤ 1.001) (hq : 0 < q)
    (hx2 : x ≤ 2*q) (hy2 : y ≤ 2*q) (ha0 : 0 < a) (hb0 : 0 < b)
    (ha : a ∈ Set.Icc (x:ℝ) X) (hb : b ∈ Set.Icc (y:ℝ) Y) :
    100000*kernelKPlus auxF (a/q) (b/q) ≤ cellKernel x X y Y q := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ha' := div_pos ha0 hq'
  have hb' := div_pos hb0 hq'
  have hc : 100000*kernelKPlus auxF (a/q) (b/q) ≤ ((100100 : ℕ):ℝ) := by
    rw [low_kernel_sort]
    have := hcap _ _ (lt_min ha' hb') min_le_max
    push_cast; linarith
  unfold cellKernel
  split_ifs with h h'
  · have h₁ : (3:ℝ)*max X Y + min X Y ≤ 2*q := by exact_mod_cast h
    have h₂ := max_le_max ha.2 hb.2
    have h₃ := min_le_min ha.2 hb.2
    rw [Nat.cast_max, Nat.cast_min] at h₁
    rw [low_kernel_zero ha' hb', mul_zero, Nat.cast_zero]
    rw [max_div_div_right hq'.le, min_div_div_right hq'.le, ← mul_div_assoc, ← add_div,
      div_le_iff₀ hq']
    linarith
  · exact hc
  · have hx : 0 < x := by omega
    have hy : 0 < y := by omega
    rw [Nat.cast_min]
    refine le_min hc ?_
    have hm : min a b ∈ Set.Icc ((min x y : ℕ):ℝ) ((min X Y : ℕ):ℝ) := by
      rw [Nat.cast_min, Nat.cast_min]
      exact ⟨min_le_min ha.1 hb.1, min_le_min ha.2 hb.2⟩
    have hM : max a b ∈ Set.Icc ((max x y : ℕ):ℝ) ((max X Y : ℕ):ℝ) := by
      rw [Nat.cast_max, Nat.cast_max]
      exact ⟨max_le_max ha.1 hb.1, max_le_max ha.2 hb.2⟩
    have h₁ := cellBound_le (lt_min hx hy) (lt_max_of_lt_left hx) hq (max_le hx2 hy2) hm hM
    have h₂ := cellBoundPlus_le (lt_max_of_lt_left hx) (lt_min hx hy) hq hM hm
    refine le_trans ?_ (low_le_upDiv _ two_pos)
    rw [low_kernel_sort, max_div_div_right hq'.le, min_div_div_right hq'.le, kernelKPlus,
      ite_eq_left (div_le_div_of_nonneg_right min_le_max hq'.le)]
    push_cast
    linarith

end LonelyRunner.Gain55
