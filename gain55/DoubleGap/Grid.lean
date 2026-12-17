module

public import DoubleGap.Tents

@[expose] public section

/-! Upper bounds for the two-grid difference in a pair intersection. -/

noncomputable section
namespace LonelyRunner.DoubleGap

def relative (p : ℕ) (x y : ℝ) : ℝ :=
  (ripple p (y-x) - ripple p (x+y)) / ((p:ℝ)*(p-1)*(4*x*y))

theorem relative_symm (p : ℕ) (x y : ℝ) : relative p x y = relative p y x := by
  have h : ripple p (y-x) = ripple p (x-y) := by
    unfold ripple
    rw [← neg_sub x y, variance_neg, mul_neg, variance_neg]
  unfold relative
  rw [h, add_comm x y, show 4*x*y = 4*y*x by ring]

theorem relative_cap {p : ℕ} (hp : 2 ≤ p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    relative p x y ≤ min (1/((p:ℝ)-1)) ((y-x)^2/(4*x*y)) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0:ℝ) < p-1 := by linarith
  have hp0 : (0:ℝ) < p := by linarith
  have h : ripple p (y-x) = ripple p |y-x| := by
    rcases le_total 0 (y-x) with hl|hl
    · rw [abs_of_nonneg hl]
    · rw [abs_of_nonpos hl]
      unfold ripple
      rw [variance_neg, mul_neg, variance_neg]
  unfold relative
  rw [h]
  have hu : |y-x| ≤ x+y := abs_le.mpr ⟨by linarith, by linarith⟩
  have ha := ripple_diff p (abs_nonneg (y-x)) hu
  have hb := (ripple_bounds hp (abs_nonneg (y-x))).2
  have hc := (ripple_bounds hp (show 0 ≤ x+y by positivity)).1
  rw [sq_abs] at ha hb
  apply le_min
  · rw [div_le_iff₀ (by positivity)]
    convert ha using 1
    field_simp; ring
  · rw [div_le_iff₀ (by positivity)]
    have hh : (y-x)^2/(4*x*y) * ((p:ℝ)*(p-1)*(4*x*y)) = p*(p-1)*(y-x)^2 := by field_simp
    rw [hh]
    linarith only [hb,hc]

theorem relative_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    relative 2 x y = (distZ (y-x)^2 - distZ (x+y)^2)/(4*x*y) := by
  unfold relative ripple
  push_cast
  rw [variance_double, variance_double]
  field_simp
  ring

theorem param_pos {n : ℝ} {v u : ℕ} (hn : 0 < n) (hv : 0 < v) (hu : 0 < u) :
    0 < parX n v u ∧ 0 < parY n v u := by
  have hg := Nat.gcd_pos_of_pos_left u hv
  unfold parX parY rad
  constructor <;> positivity

theorem param_swap (n : ℝ) (v u : ℕ) : parX n v u = parY n u v := by
  unfold parX parY
  rw [Nat.gcd_comm]

theorem parA_swap (n : ℝ) (v u : ℕ) : parA n v u = parA n u v := by
  unfold parA
  rw [param_swap n v u, param_swap n u v, add_comm]

theorem err_swap (v u : ℕ) : err v u = err u v := by
  unfold err
  rw [← neg_sub (u:ℝ) v, neg_sq, show 4*(v:ℝ)*u = 4*u*v by ring]

theorem err_param {n : ℝ} {v u : ℕ} (hn : 0 < n) (hv : 0 < v) (hu : 0 < u) :
    err v u = (parY n v u - parX n v u)^2 / (4*parX n v u*parY n v u) := by
  have hg := Nat.gcd_pos_of_pos_left u hv
  unfold err parX parY rad
  field_simp

theorem relative_eps {n : ℝ} {v u : ℕ} (hn : 0 < n) (hv : 0 < v) (hu : 0 < u) :
    eps n 2 v u = max 0 (relative 2 (parX n v u) (parY n v u)) := by
  obtain ⟨hx,hy⟩ := param_pos hn hv hu
  rw [relative_two hx hy]
  simp [eps, parA]

theorem eps_cap {n : ℝ} {s v u : ℕ} (hn : 0 < n) (hs : s=2 ∨ s=3) (hv : 0 < v) (hu : 0 < u) :
    eps n s v u ≤ min (1/((s:ℝ)-1)) (err v u) := by
  rcases hs with rfl|rfl
  · obtain ⟨hx,hy⟩ := param_pos hn hv hu
    rw [relative_eps hn hv hu, err_param hn hv hu]
    exact max_le (by norm_num; positivity) (relative_cap (by decide) hx hy)
  · norm_num [eps]

theorem eps_swap {n : ℝ} {s v u : ℕ} (hn : 0 < n) (hs : s=2 ∨ s=3) (hv : 0 < v) (hu : 0 < u) :
    eps n s v u = eps n s u v := by
  rcases hs with rfl|rfl
  · rw [relative_eps hn hv hu, relative_eps hn hu hv, relative_symm, param_swap n v u, param_swap n u v]
  · simp [eps, err_swap v u]

theorem relative_le_eps {n : ℝ} {s v u : ℕ} (hn : 0 < n) (hs : s=2 ∨ s=3) (hv : 0 < v) (hu : 0 < u) :
    relative s (parX n v u) (parY n v u) ≤ eps n s v u := by
  rcases hs with rfl|rfl
  · rw [relative_eps hn hv hu]
    exact le_max_right _ _
  · obtain ⟨hx,hy⟩ := param_pos hn hv hu
    have hc := relative_cap (p := 3) (by decide) hx hy
    norm_num [eps, err_param hn hv hu] at hc ⊢
    exact hc

private theorem bump_le {x A k : ℝ} {s : ℕ} (hx : 0 < x) (hA : 0 < A)
    (_hk : 0 ≤ k) (hs : (1:ℝ) < s) (hw : k*x ≤ A) (hw' : k*(((s:ℝ)-1)*x) ≤ A)
    (j : ℝ) : bump s x (j-A) ≤ tent k A j := by
  apply max_le_max le_rfl
  have hn : 0 < ((s:ℝ)-1)*x := mul_pos (by linarith) hx
  rw [show j/A-1 = (j-A)/A by field_simp, abs_div, abs_of_pos hA]
  rcases le_total A j with h|h
  · rw [abs_of_nonneg (by linarith : 0 ≤ j-A)]
    apply min_le_of_right_le
    apply sub_le_sub_left
    rw [← mul_div_assoc, div_le_div_iff₀ hA hn]
    convert mul_le_mul_of_nonneg_right hw' (sub_nonneg.mpr h) using 1 <;> ring
  · rw [abs_of_nonpos (by linarith : j-A ≤ 0)]
    apply min_le_of_left_le
    rw [neg_div, mul_neg, sub_neg_eq_add]
    apply add_le_add_right
    rw [← mul_div_assoc, div_le_div_iff₀ hx hA]
    convert mul_le_mul_of_nonpos_right hw (sub_nonpos.mpr h) using 1 <;> ring

theorem loss_nonneg {n : ℝ} {s v u : ℕ} (hn : 0 < n) (hs : s=2 ∨ s=3) (hu : 0 < u) (huv : u < v) :
    0 ≤ shellLoss n s v u := by
  obtain ⟨hx,hy⟩ := param_pos hn (hu.trans huv) hu
  have hxy : parX n v u ≤ parY n v u := by
    unfold parX parY rad
    gcongr
  have hA : 0 < parA n v u := add_pos hx hy
  refine div_nonneg (sub_nonneg.mpr (le_trans ?_ (tents_full _ hA (Finset.range (4*v+4*u+1))).1)) hy.le
  apply Finset.sum_le_sum
  intro j _
  apply bump_le hx hA (by norm_num)
  · rcases hs with rfl|rfl <;> norm_num
  · unfold parA; linarith
  · unfold parA
    rcases hs with rfl|rfl <;> push_cast <;> linarith

theorem eps_mixed {n : ℝ} {v u : ℕ} (hn : 0 < n) (hu : 0 < u) (huv : u < v) :
    eps n 2 v u ≤ 1/3 + shellLoss n 2 v u := by
  have hv := hu.trans huv
  obtain ⟨hx,hy⟩ := param_pos hn hv hu
  have hxy : parX n v u ≤ parY n v u := by
    unfold parX parY rad
    gcongr
  have hA : 0 < parA n v u := add_pos hx hy
  have hl := loss_nonneg hn (s := 2) (Or.inl rfl) hu huv
  rcases le_total (parY n v u) (3*parX n v u) with hr|hr
  · have he := (eps_cap hn (s := 2) (Or.inl rfl) hv hu).trans (min_le_right _ _)
    rw [err_param hn hv hu] at he
    refine he.trans (le_trans ?_ (le_add_of_nonneg_right hl))
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ 3*parY n v u - parX n v u by linarith)]
  have hq : shellSum n 2 v u ≤ parA n v u - distZ (parA n v u) := by
    refine le_trans ?_ (tents_full _ hA (Finset.range (4*v+4*u+1))).2.2
    apply Finset.sum_le_sum
    intro j _
    apply bump_le hx hA (by norm_num) (by norm_num)
    · unfold parA; linarith
    · unfold parA; push_cast; linarith
  rw [relative_eps hn hv hu, relative_two hx hy]
  apply max_le (by linarith)
  have hd := dz_diff (parY n v u - parX n v u) (parA n v u)
  rw [abs_of_nonpos (by unfold parA; linarith : parY n v u - parX n v u - parA n v u ≤ 0)] at hd
  have hdd : distZ (parY n v u - parX n v u) ≤ distZ (parA n v u) + 2*parX n v u := by
    unfold parA at *
    linarith
  have hsq := pow_le_pow_left₀ (dz_nonneg _) hdd 2
  change (distZ (parY n v u - parX n v u)^2 - distZ (parA n v u)^2) / _ ≤ _
  unfold shellLoss
  field_simp
  nlinarith only [hsq, mul_le_mul_of_nonneg_left hq hx.le, mul_le_mul_of_nonneg_left hr hx.le]

theorem pairBounds {n : ℝ} (hn : 0 < n) : PairBounds n :=
  ⟨fun _ _ _ hs hu huv => loss_nonneg hn hs hu huv,
   fun _ _ _ hs hv hu => eps_cap hn hs hv hu,
   fun _ _ _ hs hv hu => eps_swap hn hs hv hu,
   fun _ _ hu huv => eps_mixed hn hu huv⟩

end LonelyRunner.DoubleGap
