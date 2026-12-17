module

public import IntervalCubes.OrdRows
public import IntervalCubes.Spacing

/-! Counting candidates immediately below the lower endpoint of
the middle quotient arc. We keep whole periods and use a factor
of twenty in the length bound to simplify rounding. -/

@[expose] public section

namespace IntervalCubes.Cross
open Finset

variable {A : Finset ℕ} {K : ℝ} {T H : ℕ} {M : Finset ℕ} {j d u : ℕ}

lemma close (W : Window A K T H M) (hj : j ∈ M) :
    (29 : ℝ) * T / 30 ≤ j := by
  have h : (T : ℝ) < (j : ℝ) + H := by exact_mod_cast (W.near j hj).1
  linarith [W.lo,W.top]

private lemma width {η : ℝ} (W : Window A K T H M) (hj : j ∈ M)
    (D : Model A K j d u) (hη : 0 < η)
    (hs : 3 * K * ((j / d : ℕ) : ℝ) < 1600000 * η * T) : 2 ≤ η * d := by
  let q := j / d
  have hq : (q : ℝ) * d = j := by exact_mod_cast Nat.div_mul_cancel D.dvd
  have hq' : (0 : ℝ) < q := by unfold q; linarith [W.big,D.large]
  have h1 : 3 * K * q ≤ 1600000 * η * T := hs.le
  have h2 := mul_le_mul_of_nonneg_left (close W hj) hη.le
  have h3 : (2 : ℝ) * q ≤ η * j := by
    linarith only [h1,h2,mul_le_mul_of_nonneg_right W.big hq'.le]
  apply le_of_mul_le_mul_left _ hq'
  rw [← hq] at h3
  linarith only [h3]

private lemma blocks (W : Window A K T H M) (hj : j ∈ M) (D : Model A K j d u) :
    12 * (j / d / 12 * d) ≤ T ∧ T ≤ 20 * (j / d / 12 * d) := by
  let q := j / d
  have he : q * d = j := Nat.div_mul_cancel D.dvd
  have hl : 1000 ≤ q := by
    have h : (1000 : ℝ) ≤ q := by unfold q; linarith [D.large,W.big]
    exact_mod_cast h
  have h1 : 12 * (q / 12 * d) ≤ j := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right d (Nat.mul_div_le _ _)).trans he.le
  have h2 : 9 * j ≤ 10 * (12 * (q / 12 * d)) := by
    rw [← he, ← mul_assoc, ← mul_assoc 12, ← mul_assoc]
    exact Nat.mul_le_mul_right d (by omega)
  have h3 : 29 * T ≤ 30 * j := by
    exact_mod_cast (show 29 * (T : ℝ) ≤ 30 * (j : ℝ) by linarith [close W hj])
  exact ⟨h1.trans (W.near j hj).2,by change T ≤ 20 * (q / 12 * d); omega⟩

private lemma strip {η : ℝ} (hd : d % 3 = 2) (hη : 0 < η) (hu : η ≤ 1/4)
    (hw : 2 ≤ η * d) :
    ∃ R : Finset ℕ, R ⊆ range d ∧ η * d ≤ 2 * #R ∧
      ∀ x ∈ R, 1/3 - η < (x : ℝ) / d ∧ (x : ℝ) / d < 1/3 := by
  have hp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let r := ⌊η * d⌋₊
  have hr : (r : ℝ) ≤ η * d := Nat.floor_le (by positivity)
  have hl : r ≤ d / 3 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mpr
    exact_mod_cast (show (r : ℝ) * 3 ≤ d by
      linarith only [hr,mul_le_mul_of_nonneg_right hu hp.le,hp])
  refine ⟨Icc (d / 3 - r + 1) (d / 3),?_,?_,?_⟩
  · intro x hx
    have := mem_Icc.mp hx
    exact mem_range.mpr (by omega)
  · rw [Nat.card_Icc,show d / 3 + 1 - (d / 3 - r + 1) = r by omega]
    have h : η * d < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  · intro x hx
    obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
    have h1 : (d : ℝ) < 3 * ((x : ℝ) + r) :=
      by exact_mod_cast (show d < 3 * (x + r) by omega)
    have h2 : 3 * (x : ℝ) < d := by exact_mod_cast (show 3 * x < d by omega)
    rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith

lemma candidates {η : ℝ} (W : Window A K T H M) (hj : j ∈ M) (D : Model A K j d u)
    (hη : 0 < η) (hη' : η ≤ 1/4)
    (hs : 3 * K * ((j / d : ℕ) : ℝ) < 1600000 * η * T) :
    ∃ X : Finset ℕ, η * T ≤ 40 * #X ∧ ∀ x ∈ X,
      (T : ℝ)/3 ≤ x ∧ (x : ℝ) ≤ (T : ℝ)/2 ∧
      1/3 - η < (↑(u * x % d) : ℝ) / d ∧ (↑(u * x % d) : ℝ) / d < 1/3 := by
  obtain ⟨R,hR,hr,hs'⟩ := strip D.mod3 hη hη' (width W hj D hη hs)
  obtain ⟨h1,h2⟩ := blocks W hj D
  let b := j / d / 12
  let a := T / 3 + 1
  have hp : 0 < d := by have := D.order; omega
  let X := (Ico a (a + b * d)).filter fun x => u * x % d ∈ R
  refine ⟨X,?_,?_⟩
  · unfold X
    rw [residue_count hp D.unit a b R hR, Nat.cast_mul]
    have h : (T : ℝ) ≤ 20 * ((b : ℝ) * d) := by exact_mod_cast h2
    linarith only [mul_le_mul_of_nonneg_left h hη.le,
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) b)]
  · intro x hx
    obtain ⟨hx,hrx⟩ := mem_filter.mp hx
    obtain ⟨hx1,hx2⟩ := mem_Ico.mp hx
    change 12 * (b * d) ≤ T at h1
    unfold a at hx1 hx2
    refine ⟨?_,?_,hs' _ hrx⟩
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
      exact_mod_cast (show T ≤ x * 3 by omega)
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (show x * 2 ≤ T by omega)

end IntervalCubes.Cross
