module

public import IntervalCubes.OrdRows

/-! Two links in the same short window. The two tests in the first
link use distinct rows, so each hole can spoil only one candidate. -/

@[expose] public section

namespace IntervalCubes.Orders
open Finset

private lemma rows {d s : ℕ} (hd : d % 3 = 2) (hs : s < d) (hp : 0 < s)
    (hout : ¬(d < 3 * s ∧ 3 * s < 2 * d)) :
    ∃ i ∈ middle d, ∃ j ∈ middle d, i ≠ j ∧ j + s ≡ i [MOD d] := by
  unfold middle
  by_cases h : 3 * s ≤ d
  · refine ⟨2 * (d / 3) + 1, mem_Icc.mpr (by omega),
      2 * (d / 3) + 1 - s, mem_Icc.mpr (by omega), by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
  · refine ⟨d / 3 + 1, mem_Icc.mpr (by omega), d / 3 + 1 + d - s,
      mem_Icc.mpr (by omega), by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.add_mod_right _ _

private lemma hole_bound {A X : Finset ℕ} {m n d u i j : ℕ} (hij : i ≠ j)
    (hX : ∀ x ∈ X, 1 ≤ x ∧ x < n ∧ x ∈ band m d u ∧
      m + x - n ∈ band m d u ∧ u * x % d = i ∧ u * (m + x - n) % d = j) :
    #(X \ link A n) ≤ #(band m d u \ link A m) := by
  let f := fun x => if x ∈ link A m then m + x - n else x
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨h1,h2,h3,h4,_,_⟩ := hX x hx
    dsimp only [f]
    split_ifs with h
    · refine mem_sdiff.mpr ⟨h4,fun hb => hn ?_⟩
      have a := (mem_filter.mp h).2.1
      have b := (mem_filter.mp hb).2.2
      have l := (mem_Ico.mp (mem_filter.mp h4).1).1
      rw [show m - (m + x - n) = n - x by omega] at b
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h1,h2⟩,a,b⟩
    · exact mem_sdiff.mpr ⟨h3,h⟩
  · intro x hx y hy he
    obtain ⟨_,_,_,h1,h2,h3⟩ := hX x (mem_sdiff.mp hx).1
    obtain ⟨_,_,_,h4,h5,h6⟩ := hX y (mem_sdiff.mp hy).1
    have hx' := (mem_Ico.mp (mem_filter.mp h1).1).1
    have hy' := (mem_Ico.mp (mem_filter.mp h4).1).1
    dsimp only [f] at he
    split_ifs at he
    · omega
    · rw [he,h5] at h3
      exact (hij h3).elim
    · rw [he,h6] at h2
      exact (hij h2.symm).elim
    · exact he

private lemma offset {m n d u i j x : ℕ} (hd : d ∣ m) (hj : j < d)
    (h : j + u * n % d ≡ i [MOD d]) (hx : u * x % d = i) (hl : n ≤ m + x) :
    u * (m + x - n) % d = j := by
  have h0 : u * m ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
  have h1 : u * x ≡ i [MOD d] := by
    unfold Nat.ModEq
    rw [← hx, Nat.mod_mod]
  have h2 : u * n ≡ u * n % d [MOD d] := (Nat.mod_mod _ _).symm
  have h3 : u * (m + x - n) + u * n ≡ j + u * n % d [MOD d] := by
    rw [← mul_add, Nat.sub_add_cancel hl, mul_add]
    exact ((h0.add_right _).trans (by simpa using h1)).trans h.symm
  have h4 : u * (m + x - n) % d = j % d := Nat.ModEq.add_right_cancel h2 h3
  rwa [Nat.mod_eq_of_lt hj] at h4

lemma lower {A : Finset ℕ} {K : ℝ} {m n d u H : ℕ} (D : Model A K m d u)
    (h1 : m < n + H) (h2 : n < m + H) (hH : 0 < H)
    (hp : u * n % d ≠ 0) (hout : ¬arc d u n) :
    ∃ i < d, ∃ X : Finset ℕ, (∀ v ∈ X, v ∈ link A n ∧ u * v % d = i) ∧
      (2 : ℝ) * m / 3 - 2 * H - d ≤ (#X : ℝ) * d := by
  have hd : 0 < d := by have := D.order; omega
  obtain ⟨i,hi,j,hj,hij,he⟩ := rows D.mod3 (Nat.mod_lt _ hd) (Nat.pos_of_ne_zero hp) hout
  let q := (m - 2 * H) / d
  let R : Finset ℕ := {i}
  let B := (Ico H (H + q * d)).filter fun x => u * x % d ∈ R
  have hi' := middle_sub D.mod3 hi
  have hB : #B = q := by
    unfold B R
    rw [residue_count hd D.unit _ _ _ (singleton_subset_iff.mpr hi'),card_singleton,mul_one]
  have hm : ∀ x ∈ B, 1 ≤ x ∧ x < n ∧ x ∈ band m d u ∧
      m + x - n ∈ band m d u ∧ u * x % d = i ∧ u * (m + x - n) % d = j := by
    intro x hx
    obtain ⟨hx,hix⟩ := mem_filter.mp hx
    obtain ⟨hl,ht⟩ := mem_Ico.mp hx
    have hq : q * d ≤ m - 2 * H := Nat.div_mul_le_self _ _
    have hix' : u * x % d = i := mem_singleton.mp hix
    have hjx := offset D.dvd (mem_range.mp (middle_sub D.mod3 hj)) he hix' (by omega)
    exact ⟨by omega,by omega,
      mem_filter.mpr ⟨mem_Ico.mpr (by omega), (mem_middle D.mod3).mp (by rwa [hix'])⟩,
      mem_filter.mpr ⟨mem_Ico.mpr (by omega), (mem_middle D.mod3).mp (by rwa [hjx])⟩, hix',hjx⟩
  refine ⟨i,mem_range.mp hi',B ∩ link A n,fun v hv =>
    ⟨(mem_inter.mp hv).2,(hm v (mem_inter.mp hv).1).2.2.2.2.1⟩,?_⟩
  have hl : (#(B \ link A n) : ℝ) < ((m / d : ℕ) : ℝ) / 3 :=
    lt_of_le_of_lt (by exact_mod_cast hole_bound (A := A) hij hm) D.holes
  have card : #(B \ link A n) + #(B ∩ link A n) = q := by
    rw [card_sdiff_add_card_inter, hB]
  have sz : m ≤ q * d + d + 2 * H := by
    have hb := Nat.lt_mul_div_succ (m - 2 * H) hd
    rw [mul_add,mul_one,mul_comm d] at hb
    unfold q
    omega
  have hdvd := Nat.div_mul_cancel D.dvd
  have cr := congrArg (fun t : ℕ => t * d) card
  have z1 : (#(B \ link A n) : ℝ) * d + (#(B ∩ link A n) : ℝ) * d = (q : ℝ) * d := by
    rw [← add_mul]; exact_mod_cast cr
  have z2 : (m : ℝ) ≤ (q : ℝ) * d + d + 2 * H := by exact_mod_cast sz
  have z3 : ((m / d : ℕ) : ℝ) * d = m := by exact_mod_cast hdvd
  linarith [mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α := ℝ) d)]

end IntervalCubes.Orders
