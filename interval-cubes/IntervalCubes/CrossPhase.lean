module

public import IntervalCubes.CrossCount

/-! A candidate and its reflection about the middle total lie
strictly inside the two outer quotient arcs. -/

@[expose] public section

namespace IntervalCubes.Cross
open Finset

variable {A : Finset ℕ} {K : ℝ} {T H : ℕ} {M : Finset ℕ}
  {d u : ℕ → ℕ} {i j k v : ℕ}

private lemma decompose (D : Model A K j (d j) (u j)) (x : ℕ) :
    freq d u j * x = (↑((u j * x / d j : ℕ) : ℤ) : ℝ) +
      (↑(u j * x % d j) : ℝ) / d j := by
  have hp : (0 : ℝ) < d j := by exact_mod_cast (show 0 < d j by have := D.order; omega)
  have e : (↑(u j * x % d j) : ℝ) + d j * (↑(u j * x / d j : ℕ) : ℝ) = (u j : ℝ) * x :=
    by exact_mod_cast Nat.mod_add_div (u j * x) (d j)
  unfold freq
  rw [Int.cast_natCast]
  field_simp
  linarith only [e]

private lemma in_arc (D : Model A K j (d j) (u j)) {z : ℤ}
    (h1 : (1 : ℝ) / 3 < freq d u j * v - z)
    (h2 : freq d u j * v - z < 2 / 3) : arc (d j) (u j) v := by
  have hp : 0 < d j := by have := D.order; omega
  have hp' : (0 : ℝ) < d j := by exact_mod_cast hp
  have hf : Int.fract (freq d u j * v) = freq d u j * v - z := by
    calc
      _ = Int.fract (z + (freq d u j * v - z)) := by rw [add_sub_cancel]
      _ = _ := by
        rw [Int.fract_intCast_add]
        exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
  have hv : (↑(u j * v % d j) : ℝ) < d j := by exact_mod_cast Nat.mod_lt _ hp
  nth_rw 1 [decompose D v] at hf
  rw [Int.fract_intCast_add, Int.fract_eq_self.mpr
    ⟨by positivity, (div_lt_one hp').mpr hv⟩] at hf
  rw [← hf,lt_div_iff₀ hp'] at h1
  rw [← hf,div_lt_iff₀ hp'] at h2
  unfold arc
  exact_mod_cast (show (d j : ℝ) < 3 * (↑(u j * v % d j) : ℝ) ∧
    3 * (↑(u j * v % d j) : ℝ) < 2 * d j from ⟨by linarith,by linarith⟩)

private lemma move {a b t x : ℝ} (ht : 0 < t) (hd : 0 < b)
    (hs : b * t ≤ 1/3) (ha : b ≤ 200000 * a) (ha' : a ≤ b)
    (hl : t / 3 ≤ x) (hu : x ≤ 2 * t / 3) :
    b * t / 1600000 < a * x ∧ a * x ≤ 2/9 := by
  have h : 0 ≤ a := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl h,mul_le_mul_of_nonneg_right ha ht.le,
      mul_pos hd ht]
  · linarith only [mul_le_mul_of_nonneg_left hu h,mul_le_mul_of_nonneg_right ha' ht.le,hs]

lemma crossing_arcs (W : Window A K T H M) (D : ∀ m ∈ M, Model A K m (d m) (u m))
    (hi : i ∈ M) (hj : j ∈ M) (hk : k ∈ M) (hs : Spacing K T d u i j k)
    (hv : (T : ℝ) / 3 ≤ v) (hv' : (v : ℝ) ≤ T / (2 : ℝ))
    (hl : 1/3 - (freq d u k - freq d u i) * T / 1600000 <
      (↑(u j * v % d j) : ℝ) / d j)
    (hu : (↑(u j * v % d j) : ℝ) / d j < 1/3) :
    1 ≤ v ∧ v < j ∧ v ∉ band j (d j) (u j) ∧
      v ∈ band k (d k) (u k) ∧ j - v ∈ band i (d i) (u i) := by
  have ht : (0 : ℝ) < T := by linarith [W.top,W.big]
  have hj' : (j : ℝ) ≤ T := by exact_mod_cast (W.near j hj).2
  have hvj : v < j := by exact_mod_cast (show (v : ℝ) < j by linarith [close W hj])
  have he : (↑(j - v : ℕ) : ℝ) = (j : ℝ) - v := Nat.cast_sub hvj.le
  have hw : (T : ℝ) / 3 ≤ (↑(j - v : ℕ) : ℝ) := by rw [he]; linarith [close W hj]
  have hw' : (↑(j - v : ℕ) : ℝ) ≤ 2 * (T : ℝ) / 3 := by rw [he]; linarith
  have hv1 : 1 ≤ v := by
    exact_mod_cast (show (1 : ℝ) ≤ v by linarith [W.top,W.big])
  have hvk : v < k := by exact_mod_cast (show (v : ℝ) < k by linarith [close W hk])
  have hwi : j - v < i := by
    exact_mod_cast (show (↑(j - v : ℕ) : ℝ) < i by linarith [close W hi])
  have hd := sub_pos.mpr (hs.left.trans hs.right)
  have hq := decompose (D j hj) v
  refine ⟨hv1,hvj,?_,mem_filter.mpr ⟨mem_Ico.mpr ⟨hv1,hvk⟩,?_⟩,
    mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hwi⟩,?_⟩⟩
  · intro h
    have hp : (0 : ℝ) < d j := by exact_mod_cast (show 0 < d j by have := (D j hj).order; omega)
    rw [div_lt_iff₀ hp] at hu
    have h0 : (d j : ℝ) < 3 * (↑(u j * v % d j) : ℝ) :=
      by exact_mod_cast (mem_filter.mp h).2.1
    linarith
  · obtain ⟨h1,h2⟩ := move ht hd hs.width hs.gap₂ (by linarith [hs.left]) hv (by linarith)
    apply in_arc (D k hk) (z := ↑(u j * v / d j : ℕ))
    · linarith only [hl,h1,hq]
    · linarith only [hu,h2,hq]
  · obtain ⟨h1,h2⟩ := move ht hd hs.width hs.gap₁ (by linarith [hs.right]) hw hw'
    have h0 := decompose (D j hj) j
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (D j hj).dvd _), Nat.cast_zero,
      zero_div,add_zero] at h0
    apply in_arc (D i hi) (z := ↑(u j * j / d j : ℕ) - ↑(u j * v / d j : ℕ) - 1)
    · rw [Int.cast_sub,Int.cast_sub,Int.cast_one]
      linarith only [hu,h2,hq,h0,congrArg (fun t : ℝ => freq d u j * t) he]
    · rw [Int.cast_sub,Int.cast_sub,Int.cast_one]
      linarith only [hl,h1,hq,h0,congrArg (fun t : ℝ => freq d u j * t) he]

end IntervalCubes.Cross
