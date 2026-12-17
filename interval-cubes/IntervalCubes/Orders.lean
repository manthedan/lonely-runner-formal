module

public import IntervalCubes.OrdShift
public import IntervalCubes.OrdOverlap

/-! Exclusion of small odd quotient orders by comparing two totals.
Minimization is over all totals with odd *order*, including even totals. -/

@[expose] public section

namespace IntervalCubes

open Finset

variable {A : Finset ℕ} {K : ℝ} {T H : ℕ} {M : Finset ℕ}

namespace Orders

private lemma short (W : Window A K T H M) {m d u : ℕ}
    (hm : m ∈ M) (D : Model A K m d u) : 3 * K * d < T := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by have := D.order; omega)
  calc
    _ < ((m / d : ℕ) : ℝ) * d := mul_lt_mul_of_pos_right D.large hd
    _ = m := by exact_mod_cast Nat.div_mul_cancel D.dvd
    _ ≤ _ := by exact_mod_cast (W.near m hm).2

private lemma comparison (W : Window A K T H M) {m d u n e z : ℕ}
    (hm : m ∈ M) (hn : n ∈ M) (D : Model A K m d u) (E : Model A K n e z)
    (hs : (d : ℝ) ≤ K / 100) (hne : ¬ e ∣ d) :
    u * n % d = 0 ∨ arc d u n := by
  by_contra! hf
  obtain ⟨hm1,hm2⟩ := W.near m hm
  obtain ⟨hn1,hn2⟩ := W.near n hn
  have hH : 0 < H := by omega
  obtain ⟨i,hi,X,hx,hb⟩ := lower D (by omega : m < n + H) (by omega) hH hf.1 hf.2
  have hx' := upper (by omega) D.unit hi E hne X hx
  have h1 : (T : ℝ) < (m : ℝ) + H := by exact_mod_cast hm1
  have h2 : (n : ℝ) ≤ T := by exact_mod_cast hn2
  have h3 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) e)
  linarith only [short W hm D,short W hn E,h1,h2,h3,W.lo,W.top,W.big,hs,hx',hb]

private lemma scarcity (W : Window A K T H M) {m d u : ℕ} (D : Model A K m d u)
    (hod : Odd d) (hs : (d : ℝ) ≤ K / 100)
    (hall : ∀ n ∈ M, u * n % d = 0 ∨ arc d u n) : False := by
  have hd : 5 ≤ d := by have := D.mod3; rw [Nat.odd_iff] at hod; omega
  have ht : H ≤ T := by
    have h : (H : ℝ) ≤ T := by linarith [W.lo,W.top,W.big]
    exact_mod_cast h
  let R := insert 0 (middle d)
  have hr : R ⊆ range d := insert_subset (mem_range.mpr (by omega)) (middle_sub D.mod3)
  have hc := residue_upper (d := d) (u := u) (a := T - H + 1) (n := H)
    (X := M) (by omega) D.unit hr (by
      intro n hn
      obtain ⟨h1,h2⟩ := W.near n hn
      exact ⟨by omega,by omega,mem_insert.mpr ((hall n hn).imp_right (mem_middle D.mod3).mpr)⟩)
  have hc' : (#M : ℝ) * d ≤ ((H : ℝ) + d) * #R := by exact_mod_cast hc
  have hm : 3 * (#R : ℝ) ≤ (d : ℝ) + 4 := by
    have hb := card_insert_le 0 (middle d)
    have := middle_card D.mod3
    exact_mod_cast (show 3 * #R ≤ d + 4 by unfold R; omega)
  have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ (H : ℝ) + d by positivity)
  have h2 := mul_lt_mul_of_pos_right W.many hd0
  have h3 := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) H)
  have h4 := mul_le_mul_of_nonneg_right (show (d : ℝ) + 4 ≤ 0.14 * H by
    linarith [W.big,W.hi]) hd0.le
  linarith only [hc',h1,h2,h3,h4]

end Orders

/-- Every retained odd total has large quotient order. -/
theorem large_orders (W : Window A K T H M) (d u : ℕ → ℕ)
    (D : ∀ m ∈ M, Model A K m (d m) (u m)) :
    ∀ m ∈ M, Odd m → K / 100 < (d m : ℝ) := by
  intro t ht hot
  have hot' := hot.of_dvd_nat (D t ht).dvd
  let B := M.filter fun n => Odd (d n)
  have hbt : t ∈ B := mem_filter.mpr ⟨ht,hot'⟩
  obtain ⟨m,hb,hmin⟩ := exists_min_image B d ⟨t,hbt⟩
  obtain ⟨hm,hom⟩ := mem_filter.mp hb
  refine lt_of_lt_of_le ?_ (show (d m : ℝ) ≤ d t by exact_mod_cast hmin t hbt)
  by_contra! hs
  apply Orders.scarcity W (D m hm) hom hs
  intro n hn
  by_cases h : d n ∣ d m
  · have hmn := hmin n (mem_filter.mpr ⟨hn,hom.of_dvd_nat h⟩)
    have hd : d m = d n := le_antisymm hmn
      (Nat.le_of_dvd (by have := (D m hm).order; omega) h)
    left
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_mul_of_dvd_right (hd.symm ▸ (D n hn).dvd) _
  · exact Orders.comparison W hm hn (D m hm) (D n hn) hs h

end IntervalCubes
