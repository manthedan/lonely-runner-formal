module

public import IntervalCubes.OrdRows

/-! A nonzero subgroup of a cyclic quotient of order 2 modulo 3 meets
the open middle third. Shifting a row by such a multiple separates
two copies of all its allowed entries. -/

@[expose] public section

namespace IntervalCubes.Orders

open Finset

private lemma step_pos {e r : ℕ} (hr : 0 < r) (hl : 3 * r < e) :
    ∃ k : ℕ, k ≤ e ∧ e < 3 * (k * r) ∧ 3 * (k * r) < 2 * e := by
  have h := Nat.lt_mul_div_succ e (show 0 < 3 * r by omega)
  have l := Nat.mul_div_le e (3 * r)
  let k := e / (3 * r) + 1
  have u : e < 3 * (k * r) := by unfold k; convert h using 1; ring
  have v : 3 * (k * r) < 2 * e := by unfold k; nlinarith
  exact ⟨k, by nlinarith,u,v⟩

private lemma hit {e r : ℕ} (he : e % 3 = 2) (hr : 0 < r) (hle : r < e) :
    ∃ k : ℕ, k ≤ e ∧ arc e k r := by
  by_cases hs : 3 * r < e
  · obtain ⟨k,hk,hl,hu⟩ := step_pos (e := e) hr hs
    refine ⟨k,hk,?_⟩
    rw [arc, Nat.mod_eq_of_lt (show k * r < e by omega)]
    exact ⟨hl,hu⟩
  by_cases hb : 2 * e < 3 * r
  · obtain ⟨k,hk,hl,hu⟩ := step_pos (e := e) (show 0 < e - r by omega) (by omega)
    have g : k * r + k * (e - r) ≡ 0 [MOD e] := by
      rw [← mul_add, Nat.add_sub_of_le hle.le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    have h : e - k * (e - r) + k * (e - r) ≡ 0 [MOD e] := by
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have a := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (g.trans h.symm)
    change k * r % e = (e - k * (e - r)) % e at a
    rw [Nat.mod_eq_of_lt (show e - k * (e - r) < e by omega)] at a
    refine ⟨k,hk,?_⟩
    rw [arc,a]
    omega
  exact ⟨1,by omega,by rw [arc,one_mul,Nat.mod_eq_of_lt hle]; omega⟩

lemma shift {d e z : ℕ} (he : e % 3 = 2) (hz : Nat.Coprime z e) (hn : ¬ e ∣ d) :
    ∃ k : ℕ, k ≤ e ∧ arc e z (k * d) := by
  have hp : 0 < z * d % e :=
    Nat.pos_of_ne_zero fun h => hn (hz.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h))
  obtain ⟨k,hk,ha⟩ := hit he hp (Nat.mod_lt _ (by omega))
  have h : z * (k * d) % e = k * (z * d % e) % e := by
    rw [Nat.mul_mod_mod, mul_left_comm]
  exact ⟨k,hk,by rwa [arc,h]⟩

lemma arc_free {e z x y : ℕ} (hx : arc e z x) (hy : arc e z y) : ¬ arc e z (x+y) := by
  unfold arc at *
  rw [mul_add,Nat.add_mod]
  by_cases hl : z * x % e + z * y % e < e
  · rw [Nat.mod_eq_of_lt hl]
    omega
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt hl), Nat.mod_eq_of_lt (by omega)]
    omega

lemma shifted_count {d u n e z i : ℕ} {X : Finset ℕ}
    (hd : 0 < d) (hu : Nat.Coprime u d) (hi : i < d)
    (he : e % 3 = 2) (hz : Nat.Coprime z e) (hn : ¬ e ∣ d)
    (hx : ∀ v ∈ X, v < n ∧ u * v % d = i ∧ arc e z v) :
    2 * #X * d ≤ n + e * d + d := by
  obtain ⟨k,hk,ha⟩ := shift he hz hn
  let Y := X.image (fun v => v + k * d)
  have dis : Disjoint X Y := by
    refine disjoint_left.mpr fun x hx' hy => ?_
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact arc_free (hx v hv).2.2 ha (hx _ hx').2.2
  have sz : #(X ∪ Y) = 2 * #X := by
    rw [card_union_of_disjoint dis, show #Y = #X from card_image_of_injective _
      (fun _ _ h => Nat.add_right_cancel h),two_mul]
  have h := residue_upper (a := 0) (n := n + e * d) (X := X ∪ Y) (R := {i})
    hd hu (singleton_subset_iff.mpr (mem_range.mpr hi)) (by
      intro x h
      refine ⟨Nat.zero_le _,?_⟩
      rw [zero_add,mem_singleton]
      rcases mem_union.mp h with h | h
      · obtain ⟨hv,hv',_⟩ := hx x h
        exact ⟨by omega,hv'⟩
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        obtain ⟨h1,h2,_⟩ := hx v hv
        refine ⟨Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right d hk),?_⟩
        rw [mul_add,← mul_assoc u k, Nat.add_mul_mod_self_right,h2])
  rwa [sz,card_singleton,mul_one] at h

lemma upper {A : Finset ℕ} {K : ℝ} {d u n e z i : ℕ}
    (hd : 0 < d) (hu : Nat.Coprime u d) (hi : i < d)
    (D : Model A K n e z) (hn : ¬ e ∣ d)
    (X : Finset ℕ) (hx : ∀ v ∈ X, v ∈ link A n ∧ u * v % d = i) :
    2 * (#X : ℝ) * d ≤ n + (e : ℝ) * d + d + 0.006 * K * d := by
  let Z := X.filter fun v => v ∈ band n e z
  have hl := shifted_count (n := n) (X := Z) hd hu hi D.mod3 D.unit hn (by
    intro v hv
    obtain ⟨hv,hb⟩ := mem_filter.mp hv
    exact ⟨(mem_Ico.mp (mem_filter.mp hb).1).2,(hx v hv).2,(mem_filter.mp hb).2⟩)
  have hs : X \ Z ⊆ link A n \ band n e z := by
    intro v hv
    obtain ⟨hv,hz⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(hx v hv).1,fun h => hz (mem_filter.mpr ⟨hv,h⟩)⟩
  have h1 : 2 * (#Z : ℝ) * d ≤ n + (e : ℝ) * d + d := by exact_mod_cast hl
  have h2 : (#(X \ Z) : ℝ) < 0.003 * K :=
    lt_of_le_of_lt (by exact_mod_cast card_le_card hs) D.loss
  have h3 : (#(X \ Z) : ℝ) + #Z = #X := by
    exact_mod_cast card_sdiff_add_card_eq_card (show Z ⊆ X from filter_subset _ _)
  rw [← h3]
  linarith [mul_le_mul_of_nonneg_right h2.le (Nat.cast_nonneg (α := ℝ) d)]

end IntervalCubes.Orders
