module

public import Paper3RiffordArrival.Budget
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The median cut and the bound for the total loss

The rest of the statement about finite sequences in `Budget`. Row `i < n` has weight `w i` on the left
side of the cut and `1 - w i` on the right side. On the right side the pair inequality is solved from
the largest scale down by the reverse recurrence (4.17); on the left side the losses themselves are
used. `cut_bound` is Lemma 4.4 and `loss_bound` the conclusion of Steps 3 to 5: the total loss is at
most `1 - η³ / 864`.
-/

public section
noncomputable section

namespace Paper3

open Finset

/-- The reverse recurrence (4.17): `r j = 1 - ∑_{j < i < n} c j i * r i`, solved from the largest
index down. -/
def rev (c : ℕ → ℕ → ℝ) (n j : ℕ) : ℝ := 1 - ∑ i : Ioo j n, c j i * rev c n i
termination_by n - j
decreasing_by
  have := mem_Ioo.mp i.2
  omega

theorem rev_eq (c : ℕ → ℕ → ℝ) (n j : ℕ) : rev c n j = 1 - ∑ i ∈ Ioo j n, c j i * rev c n i := by
  rw [rev, sum_coe_sort (Ioo j n) fun i => c j i * rev c n i]

/-- The solution of the reverse recurrence stays in `[0, 1]` if each row of coefficients is dominated
by a budget of total at most `1`. -/
theorem rev_mem {c : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {n : ℕ} (hβ : ∀ i < n, 0 ≤ β i)
    (hc : ∀ i j, i < j → j < n → 0 ≤ c i j ∧ c i j ≤ β j) (hs : ∑ i ∈ range n, β i ≤ 1) (j : ℕ) :
    0 ≤ rev c n j ∧ rev c n j ≤ 1 := by
  induction hd : n - j using Nat.strong_induction_on generalizing j with
  | _ d ih =>
    have h : ∀ i ∈ Ioo j n, 0 ≤ c j i * rev c n i ∧ c j i * rev c n i ≤ β i := fun i hi => by
      rw [mem_Ioo] at hi
      have h1 := ih (n - i) (by omega) i rfl
      have h2 := hc j i hi.1 hi.2
      exact ⟨mul_nonneg h2.1 h1.1, (mul_le_of_le_one_right h2.1 h1.2).trans h2.2⟩
    have h3 : ∑ i ∈ Ioo j n, c j i * rev c n i ≤ 1 := by
      refine (sum_le_sum fun i hi => (h i hi).2).trans (le_trans ?_ hs)
      exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ioo.mp hi).2)
        fun i hi _ => hβ i (mem_range.mp hi)
    rw [rev_eq]
    exact ⟨by linarith, by linarith [sum_nonneg fun i hi => (h i hi).1]⟩

/-- The median cut: at half of the total budget, one row is divided in proportion. -/
theorem exists_cut {b : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hb : ∀ i < n, 0 ≤ b i) :
    ∃ (p : ℕ) (w : ℕ → ℝ), p < n ∧ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ (∀ i < p, w i = 1) ∧
      (∀ i, p < i → w i = 0) ∧ ∑ i ∈ range n, w i * b i = (∑ i ∈ range n, b i) / 2 ∧
      ∑ i ∈ range n, (1 - w i) * b i = (∑ i ∈ range n, b i) / 2 := by
  classical
  set T := ∑ i ∈ range n, b i with hT
  have hT0 : 0 ≤ T := sum_nonneg fun i hi => hb i (mem_range.mp hi)
  have hex : ∃ p, T / 2 ≤ ∑ i ∈ range (p + 1), b i := ⟨n - 1, by
    rw [Nat.sub_add_cancel hn]; linarith⟩
  set p := Nat.find hex with hp
  have hp1 : T / 2 ≤ ∑ i ∈ range (p + 1), b i := Nat.find_spec hex
  have hpn : p < n := by
    refine (Nat.find_min' hex (m := n - 1) ?_).trans_lt (by omega)
    rw [Nat.sub_add_cancel hn]; linarith
  have hp2 : ∑ i ∈ range p, b i ≤ T / 2 := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h, sum_range_zero]; linarith
    · have := Nat.find_min hex (m := p - 1) (by omega)
      rw [Nat.sub_add_cancel h] at this
      linarith
  rw [sum_range_succ] at hp1
  have hbp := hb p hpn
  obtain ⟨θ, h0, h1, hθ⟩ : ∃ θ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∑ i ∈ range p, b i + θ * b p = T / 2 := by
    rcases hbp.eq_or_lt with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; linarith⟩
    · refine ⟨(T / 2 - ∑ i ∈ range p, b i) / b p, div_nonneg (by linarith) hbp, ?_, ?_⟩
      · rw [div_le_one h]; linarith
      · rw [div_mul_cancel₀ _ h.ne']; ring
  set w : ℕ → ℝ := fun i => if i < p then 1 else if i = p then θ else 0 with hw
  have hw1 : ∀ i < p, w i = 1 := fun i hi => ite_eq_left hi
  have hw2 : w p = θ := (ite_eq_right (lt_irrefl p)).trans (ite_eq_left rfl)
  have hw3 : ∀ i, p < i → w i = 0 := fun i hi =>
    (ite_eq_right hi.not_gt).trans (ite_eq_right hi.ne')
  have hsum : ∑ i ∈ range n, w i * b i = T / 2 := by
    rw [← sum_subset (range_subset_range.mpr hpn) fun i _ hi => ?_, sum_range_succ, hw2, ← hθ]
    · congr 1
      exact sum_congr rfl fun i hi => by rw [hw1 i (mem_range.mp hi), one_mul]
    · rw [hw3 i (by have := mt mem_range.mpr hi; omega), zero_mul]
  refine ⟨p, w, hpn, fun i => ?_, hw1, hw3, hsum, ?_⟩
  · simp only [hw]
    split_ifs <;> constructor <;> linarith
  · simp_rw [sub_mul, one_mul, sum_sub_distrib, hsum]
    linarith

/-- Lemma 4.4. Rows `i < n` have weight `w i` on the left side and `1 - w i` on the right side. The
losses `lr` on the right side are given by the reverse recurrence. -/
theorem cut_bound {n p : ℕ} {a b L w : ℕ → ℝ} {H : ℝ} (hH : 1 ≤ H) (hpn : p < n)
    (ha : ∀ i < n, 0 < a i) (hmono : ∀ i j, i ≤ j → j < n → a i ≤ a j)
    (hL : ∀ i < n, 0 ≤ L i)
    (hpair : ∀ i < n, L i ≤ b i * (1 - ∑ j ∈ range i, (1 - min 1 (H * (a j / a i))) * L j))
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hw1 : ∀ i < p, w i = 1) (hw0 : ∀ i, p < i → w i = 0)
    {r : ℕ → ℝ} (hr : ∀ i < n, 0 ≤ r i)
    (hrec : ∀ i < n, r i = 1 - ∑ j ∈ Ioo i n, (1 - min 1 (H * (a i / a j))) *
      ((1 - w j) * b j * r j)) (hb : ∀ i < n, 0 ≤ b i) :
    (1 - ∑ i ∈ range n, w i * L i) * (1 - ∑ i ∈ range n, (1 - w i) * b i * r i) -
      (∑ i ∈ range n, min 1 (H / (a p / a i)) * (w i * L i)) *
        (∑ i ∈ range n, min 1 (H / (a i / a p)) * ((1 - w i) * b i * r i)) ≤
      1 - ∑ i ∈ range n, L i := by
  set l : ℕ → ℝ := fun i => w i * L i with hl
  set lr : ℕ → ℝ := fun i => (1 - w i) * b i * r i with hlr
  set G : ℕ → ℕ → ℝ := fun i j => 1 - min 1 (H * (a i / a j)) with hG
  have hl0 : ∀ i < n, 0 ≤ l i := fun i hi => mul_nonneg (hw i).1 (hL i hi)
  have hlr0 : ∀ i < n, 0 ≤ lr i := fun i hi =>
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (hw i).2) (hb i hi)) (hr i hi)
  -- multiply the pair inequality by `lr j / b j` and sum
  have h1 : ∑ j ∈ range n, (1 - w j) * r j * L j ≤
      ∑ j ∈ range n, lr j - ∑ j ∈ range n, ∑ i ∈ range j, L i * (G i j * lr j) := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    have hj := mem_range.mp hj
    have h2 := mul_le_mul_of_nonneg_left (hpair j hj)
      (mul_nonneg (sub_nonneg.mpr (hw j).2) (hr j hj))
    refine h2.trans_eq ?_
    have h3 : ∑ i ∈ range j, L i * (G i j * lr j) = lr j * ∑ i ∈ range j, G i j * L i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [h3, hlr]
    ring
  have h2 : ∑ j ∈ range n, ∑ i ∈ range j, L i * (G i j * lr j) =
      ∑ i ∈ range n, L i * (1 - r i) := by
    rw [sum_comm' (s' := fun i => Ioo i n) (t' := range n)]
    · refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum, hrec i (mem_range.mp hi)]
      ring
    · intro x y
      simp only [mem_range, mem_Ioo]
      omega
  -- the pairs across the cut
  have h3 : ∀ i ∈ range n, l i * ∑ j ∈ range n,
      (1 - min 1 (H / (a p / a i)) * min 1 (H / (a j / a p))) * lr j ≤ l i * (1 - r i) := by
    intro i hi
    have hin := mem_range.mp hi
    rcases lt_or_ge p i with hpi | hip
    · simp [hl, hw0 i hpi]
    refine mul_le_mul_of_nonneg_left ?_ (hl0 i hin)
    rw [hrec i hin, sub_sub_cancel]
    have h4 : ∑ j ∈ Ioo i n, G i j * lr j = ∑ j ∈ range n, if i < j then G i j * lr j else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext j
      simp [and_comm]
    refine le_of_le_of_eq (sum_le_sum fun j hj => ?_) h4.symm
    have hjn := mem_range.mp hj
    have hai := ha i hin
    have haj := ha j hjn
    have hap := ha p hpn
    rcases lt_or_ge j p with hjp | hpj
    · have : lr j = 0 := by simp [hlr, hw1 j hjp]
      simp [this]
    · split_ifs with hij
      · refine mul_le_mul_of_nonneg_right ?_ (hlr0 j hjn)
        have hx : 1 ≤ a p / a i := (one_le_div hai).mpr (hmono i p hip hpn)
        have hy : 1 ≤ a j / a p := (one_le_div hap).mpr (hmono p j hpj hjn)
        have e : H * (a i / a j) = H / (a p / a i * (a j / a p)) := by field_simp
        rw [hG]
        dsimp only
        rw [e]
        generalize a p / a i = x at hx
        generalize a j / a p = y at hy
        have hx0 : 0 < x := by linarith
        have hy0 : 0 < y := by linarith
        have hHx : 0 < H / x := div_pos (by linarith) hx0
        have hHy : 0 < H / y := div_pos (by linarith) hy0
        have e1 : H / (x * y) = H / x / y := (div_div _ _ _).symm
        have e2 : H / (x * y) = H / y / x := by rw [mul_comm, div_div]
        have e3 : H / x * (H / y) = H * (H / (x * y)) := by field_simp
        have e4 : 0 < H / (x * y) := by positivity
        have h5 : min 1 (H / (x * y)) ≤ min 1 (H / x) * min 1 (H / y) := by
          rcases le_total 1 (H / x) with h6 | h6 <;> rcases le_total 1 (H / y) with h7 | h7
          · rw [min_eq_left h6, min_eq_left h7, one_mul]; exact min_le_left _ _
          · rw [min_eq_left h6, min_eq_right h7, one_mul, e2]
            exact (min_le_right _ _).trans (div_le_self hHy.le hx)
          · rw [min_eq_right h6, min_eq_left h7, mul_one, e1]
            exact (min_le_right _ _).trans (div_le_self hHx.le hy)
          · rw [min_eq_right h6, min_eq_right h7, e3]
            exact (min_le_right _ _).trans (le_mul_of_one_le_left e4.le hH)
        linarith
      · have h5 : i = p := by omega
        have h6 : j = p := by omega
        rw [h5, h6, div_self hap.ne', div_one, min_eq_left hH]
        simp
  have h4 := sum_le_sum h3
  -- collect
  have h5 : ∑ i ∈ range n, L i = ∑ i ∈ range n, l i + (∑ j ∈ range n, (1 - w j) * r j * L j +
      ∑ i ∈ range n, L i * (1 - r i) - ∑ i ∈ range n, l i * (1 - r i)) := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hl]
    ring
  have h6 : ∑ i ∈ range n, l i * ∑ j ∈ range n,
      (1 - min 1 (H / (a p / a i)) * min 1 (H / (a j / a p))) * lr j =
      (∑ i ∈ range n, l i) * (∑ i ∈ range n, lr i) -
      (∑ i ∈ range n, min 1 (H / (a p / a i)) * l i) *
        (∑ i ∈ range n, min 1 (H / (a i / a p)) * lr i) := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h6] at h4
  rw [h2] at h1
  linarith

/-- Steps 3 to 5 of the proof of Theorem 1.5. -/
theorem loss_bound {n : ℕ} {a b L : ℕ → ℝ} {δ η H R : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 8) (hδη : δ ≤ η) (hη : η ≤ 1) (hH : H * δ = 10) (hR0 : 0 < R)
    (hR : R * max δ (η ^ 2 / 16) = 8 * H ^ 2)
    (ha : ∀ i < n, 0 < a i) (hmono : ∀ i j, i ≤ j → j < n → a i ≤ a j)
    (hb : ∀ i < n, 0 ≤ b i) (hL : ∀ i < n, 0 ≤ L i)
    (hpair : ∀ i < n, L i ≤ b i * (1 - ∑ j ∈ range i, (1 - min 1 (H * (a j / a i))) * L j))
    (htot : ∑ i ∈ range n, b i ≤ 2 * (1 - δ))
    (hwin : ∀ c, 0 < c → ∑ i ∈ range n with c ≤ a i ∧ a i ≤ R ^ 2 * c, b i ≤ 1 - η / 2) :
    η ^ 3 / 864 ≤ 1 - ∑ i ∈ range n, L i := by
  have hH80 : 80 ≤ H := by nlinarith
  have hH0 : 0 < H := by linarith
  obtain ⟨p, w, hpn, hw, hw1, hw0, hsl, hsr⟩ := exists_cut hn hb
  have hap := ha p hpn
  have hbl : ∀ i < n, 0 ≤ w i * b i := fun i hi => mul_nonneg (hw i).1 (hb i hi)
  have hbr : ∀ i < n, 0 ≤ (1 - w i) * b i := fun i hi =>
    mul_nonneg (sub_nonneg.mpr (hw i).2) (hb i hi)
  have hmin : ∀ x, 0 ≤ x → 0 ≤ 1 - min 1 (H * x) ∧ 1 - min 1 (H * x) ≤ 1 := fun x hx =>
    ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ (le_min zero_le_one (by positivity))⟩
  have hdiv : ∀ i < n, ∀ j < n, 0 ≤ a i / a j := fun i hi j hj => (div_pos (ha i hi) (ha j hj)).le
  -- coefficients of rows that are not beyond each other vanish
  have hzero : ∀ i j, i ≤ j → j < n → 1 - min 1 (H * (a j / a i)) = 0 := fun i j hij hj => by
    have : 1 ≤ a j / a i := (one_le_div (ha i (by omega))).mpr (hmono i j hij hj)
    rw [min_eq_left (by nlinarith), sub_self]
  -- the reverse recurrence
  set r := rev (fun j i => (1 - min 1 (H * (a j / a i))) * ((1 - w i) * b i)) n with hr
  have hr01 : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := by
    refine rev_mem (β := fun i => (1 - w i) * b i) hbr (fun i j hij hj => ?_) (by linarith)
    have := hmin _ (hdiv i (by omega) j hj)
    exact ⟨mul_nonneg this.1 (hbr j hj), mul_le_of_le_one_left (hbr j hj) this.2⟩
  have hrec : ∀ i < n, r i = 1 - ∑ j ∈ Ioo i n, (1 - min 1 (H * (a i / a j))) *
      ((1 - w j) * b j * r j) := fun i _ => by
    rw [hr, rev_eq]
    exact congrArg _ (sum_congr rfl fun j _ => by ring)
  have hLb : ∀ i < n, L i ≤ b i := fun i hi => by
    refine (hpair i hi).trans (mul_le_of_le_one_right (hb i hi) (sub_le_self _ ?_))
    exact sum_nonneg fun j hj => by
      have := mem_range.mp hj
      exact mul_nonneg (hmin _ (hdiv j (by omega) i hi)).1 (hL j (by omega))
  have hR2 : 4 * H ^ 2 ≤ R ^ 2 := by
    have h1 : max δ (η ^ 2 / 16) ≤ 1 := max_le (by linarith) (by nlinarith)
    have h2 : 8 * H ^ 2 ≤ R := by rw [← hR]; exact mul_le_of_le_one_right hR0.le h1
    have h3 : 2 * H ≤ R := by nlinarith
    calc 4 * H ^ 2 = (2 * H) ^ 2 := by ring
      _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  -- the window around one row
  have hnear : ∀ i < n, ∑ j ∈ range n with a j ≤ 2 * H * a i ∧ a i ≤ 2 * H * a j, b j ≤
      1 - η / 2 := fun i hi => by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun j hj _ => ?_)
      (hwin (a i / (2 * H)) (div_pos (ha i hi) (by positivity)))
    · intro j hj
      simp only [mem_filter] at hj ⊢
      refine ⟨hj.1, by rw [div_le_iff₀ (by positivity)]; linarith [hj.2.2], hj.2.1.trans ?_⟩
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hR2 (ha i hi).le
      linarith
    · exact hb j (mem_range.mp (mem_filter.mp hj).1)
  -- the left side
  have hl0 : ∀ i ∈ range n, 0 ≤ w i * L i := fun i hi =>
    mul_nonneg (hw i).1 (hL i (mem_range.mp hi))
  have hlb : ∀ i ∈ range n, w i * L i ≤ w i * b i := fun i hi =>
    mul_le_mul_of_nonneg_left (hLb i (mem_range.mp hi)) (hw i).1
  have hlx : ∀ i ∈ range n, 0 < a p / a i := fun i hi => div_pos hap (ha i (mem_range.mp hi))
  have hls : ∀ i ∈ range n, w i * L i ≤ w i * b i * (1 - ∑ j ∈ range n,
      (1 - min 1 (H * (a p / a i / (a p / a j)))) * (w j * L j)) := by
    intro i hi
    have hin := mem_range.mp hi
    rcases lt_or_ge p i with hpi | hip
    · simp [hw0 i hpi]
    have h1 : ∑ j ∈ range n, (1 - min 1 (H * (a p / a i / (a p / a j)))) * (w j * L j) =
        ∑ j ∈ range i, (1 - min 1 (H * (a j / a i))) * L j := by
      refine (sum_subset_zero_on_sdiff (range_subset_range.mpr hin.le) (fun j hj => ?_)
        fun j hj => ?_).symm
      · rw [mem_sdiff, mem_range, mem_range, not_lt] at hj
        rw [div_div_div_cancel_left₀ _ _ hap.ne', hzero i j hj.2 hj.1, zero_mul]
      · rw [div_div_div_cancel_left₀ _ _ hap.ne', hw1 j (by have := mem_range.mp hj; omega),
          one_mul]
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpair i hin) (hw i).1
  have hln : ∀ i ∈ range n, w i * b i ≠ 0 → ∑ j ∈ range n with
      a p / a j ≤ 2 * H * (a p / a i) ∧ a p / a i ≤ 2 * H * (a p / a j), w j * b j ≤
        1 - η / 2 := by
    intro i hi _
    have hin := mem_range.mp hi
    refine le_trans ?_ (hnear i hin)
    refine (sum_le_sum fun j hj => mul_le_of_le_one_left
      (hb j (mem_range.mp (mem_filter.mp hj).1)) (hw j).2).trans (le_of_eq ?_)
    refine sum_congr (filter_congr fun j hj => ?_) fun _ _ => rfl
    have h1 := ha j (mem_range.mp hj)
    have h2 := ha i hin
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ h1 h2, div_le_div_iff₀ h2 h1, and_comm]
    refine and_congr ?_ ?_
    · rw [show 2 * H * a p * a i = a p * (2 * H * a i) by ring, mul_le_mul_iff_right₀ hap]
    · rw [show 2 * H * a p * a j = a p * (2 * H * a j) by ring, mul_le_mul_iff_right₀ hap]
  have hPl := side_P hη hlx hl0 hlb hls (by linarith) hln
  have hYl := side_Y hδ hδ' hδη hη hH hR hlx hl0 hlb hls (by linarith) hPl
  -- the right side
  have hr0 : ∀ i ∈ range n, 0 ≤ (1 - w i) * b i * r i := fun i hi =>
    mul_nonneg (hbr i (mem_range.mp hi)) (hr01 i).1
  have hrb : ∀ i ∈ range n, (1 - w i) * b i * r i ≤ (1 - w i) * b i := fun i hi =>
    mul_le_of_le_one_right (hbr i (mem_range.mp hi)) (hr01 i).2
  have hrx : ∀ i ∈ range n, 0 < a i / a p := fun i hi => div_pos (ha i (mem_range.mp hi)) hap
  have hrs : ∀ i ∈ range n, (1 - w i) * b i * r i ≤ (1 - w i) * b i * (1 - ∑ j ∈ range n,
      (1 - min 1 (H * (a i / a p / (a j / a p)))) * ((1 - w j) * b j * r j)) := by
    intro i hi
    have hin := mem_range.mp hi
    refine le_of_eq ?_
    conv_lhs => rw [hrec i hin]
    congr 2
    refine sum_subset_zero_on_sdiff (fun j hj => mem_range.mpr (mem_Ioo.mp hj).2) (fun j hj => ?_)
      fun j _ => ?_
    · rw [mem_sdiff, mem_range, mem_Ioo] at hj
      rw [div_div_div_cancel_right₀ hap.ne', hzero j i (by omega) hin, zero_mul]
    · rw [div_div_div_cancel_right₀ hap.ne']
  have hrn : ∀ i ∈ range n, (1 - w i) * b i ≠ 0 → ∑ j ∈ range n with
      a j / a p ≤ 2 * H * (a i / a p) ∧ a i / a p ≤ 2 * H * (a j / a p), (1 - w j) * b j ≤
        1 - η / 2 := by
    intro i hi _
    have hin := mem_range.mp hi
    refine le_trans ?_ (hnear i hin)
    refine (sum_le_sum fun j hj => mul_le_of_le_one_left
      (hb j (mem_range.mp (mem_filter.mp hj).1)) (sub_le_self 1 (hw j).1)).trans (le_of_eq ?_)
    refine sum_congr (filter_congr fun j hj => ?_) fun _ _ => rfl
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hap,
      div_le_div_iff_of_pos_right hap]
  have hPr := side_P hη hrx hr0 hrb hrs (by linarith) hrn
  have hYr := side_Y hδ hδ' hδη hη hH hR hrx hr0 hrb hrs (by linarith) hPr
  -- the near rows of both sides lie in one window
  have hAA : ∑ i ∈ range n with a p / a i ≤ R, w i * b i +
      ∑ i ∈ range n with a i / a p ≤ R, (1 - w i) * b i ≤ 1 - η / 2 := by
    refine le_trans ?_ (hwin (a p / R) (by positivity))
    simp only [sum_filter]
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hin := mem_range.mp hi
    have hai := ha i hin
    have hbi := hb i hin
    have hR1 : 1 ≤ R := by nlinarith
    have e : R ^ 2 * (a p / R) = R * a p := by field_simp
    simp only [e, div_le_iff₀ hai, div_le_iff₀ hap, div_le_iff₀ hR0]
    rcases lt_trichotomy i p with h | h | h
    · have h1 : a i ≤ R * a p := (hmono i p h.le hpn).trans (le_mul_of_one_le_left hap.le hR1)
      simp only [hw1 i h, h1, and_true, sub_self, zero_mul, ite_self, add_zero, one_mul,
        mul_comm R (a i), le_refl]
    · subst h
      have h1 : a i ≤ R * a i := le_mul_of_one_le_left hap.le hR1
      have h2 : a i ≤ a i * R := le_mul_of_one_le_right hap.le hR1
      simp only [h1, h2, and_self, ite_true]
      linarith
    · have h1 : a p ≤ a i * R := (hmono p i h.le hin).trans (le_mul_of_one_le_right hai.le hR1)
      simp only [hw0 i h, h1, true_and, sub_zero, zero_mul, ite_self, zero_add, one_mul, le_refl]
  have hcut := cut_bound (by linarith) hpn ha hmono hL hpair hw hw1 hw0
    (fun i _ => (hr01 i).1) hrec hb
  refine le_trans ?_ hcut
  -- conclusion
  have hη0 : 0 < η := by linarith
  have hYl0 : 0 ≤ ∑ i ∈ range n, min 1 (H / (a p / a i)) * (w i * L i) := sum_nonneg fun i hi =>
    mul_nonneg (le_min zero_le_one (div_nonneg hH0.le (hlx i hi).le)) (hl0 i hi)
  have hYr0 : 0 ≤ ∑ i ∈ range n, min 1 (H / (a i / a p)) * ((1 - w i) * b i * r i) :=
    sum_nonneg fun i hi =>
      mul_nonneg (le_min zero_le_one (div_nonneg hH0.le (hrx i hi).le)) (hr0 i hi)
  generalize ∑ i ∈ range n, min 1 (H / (a p / a i)) * (w i * L i) = Y at *
  generalize ∑ i ∈ range n, min 1 (H / (a i / a p)) * ((1 - w i) * b i * r i) = Y' at *
  generalize 1 - ∑ i ∈ range n, w i * L i = P at *
  generalize 1 - ∑ i ∈ range n, (1 - w i) * b i * r i = P' at *
  generalize ∑ i ∈ range n with a p / a i ≤ R, w i * b i = A at *
  generalize ∑ i ∈ range n with a i / a p ≤ R, (1 - w i) * b i = A' at *
  have hW : η / 12 ≤ P + Y := by linarith
  have hW' : η / 12 ≤ P' + Y' := by linarith
  have h1 := mul_le_mul_of_nonneg_right hYl (show 0 ≤ P' + Y' by linarith)
  have h2 := mul_le_mul_of_nonneg_left hYr (show 0 ≤ P + Y by linarith)
  have h3 : η / 12 * (η / 12) ≤ (P + Y) * (P' + Y') := mul_le_mul hW hW' (by positivity)
    (by linarith)
  have h4 := mul_le_mul_of_nonneg_right hAA (show 0 ≤ (P + Y) * (P' + Y') by nlinarith)
  have h5 := mul_le_mul_of_nonneg_left h3 hη0.le
  nlinarith

end Paper3
