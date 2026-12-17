module

public import RankThree.LineStep
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! One-dimensional integer lifting. Integrate an approximate character on
the cycle and use the two complementary error bounds on a zero set. -/

public section
namespace RankThree
open Finset
variable {ι : Type} {p e : ℕ} {M : ℤ} {a : ι → ZMod p} {c : ι → ZMod e}
  {S B C : Finset ι} {j : ι} {F : ZMod p → ZMod e}

theorem tube [DecidableEq ι] (hm : 0 ≤ M) (he : 200*M < e)
    (a : ι → ZMod p) (x : ι → ℤ) (bound : ∀ i ∈ S, |x i| ≤ 34*M)
    (H : ZMod p → ℤ) (zero : H 0 = 0)
    (step : ∀ i ∈ S, ∀ t, |H (t+a i) - H t| ≤ 32*M)
    (U : Finset ι) (hu : U ⊆ S)
    (h : ∀ V ⊆ U, ∃ z : ℤ, |z| ≤ 2*M ∧
      (z : ZMod e) = (((∑ i ∈ V, x i) - H (∑ i ∈ V, a i) : ℤ) : ZMod e)) :
    |(∑ i ∈ U, x i) - H (∑ i ∈ U, a i)| ≤ 2*M := by
  induction U using Finset.induction_on with
  | empty => simp [zero, hm]
  | @insert i U hi ih =>
    have hs := (subset_insert i U).trans hu
    have hh := ih hs (fun V hv => h V (hv.trans (subset_insert _ _)))
    obtain ⟨z, hz, ez⟩ := h _ (Subset.refl _)
    have hb : |(∑ k ∈ insert i U, x k) - H (∑ k ∈ insert i U, a k)| ≤ 68*M := by
      rw [sum_insert hi, sum_insert hi, add_comm (a i)]
      have := abs_le.mp (step i (hu (mem_insert_self _ _)) (∑ k ∈ U, a k))
      have := abs_le.mp (bound i (hu (mem_insert_self _ _)))
      have := abs_le.mp hh
      rw [abs_le]
      omega
    rwa [← small_unique (M := 68*M) (by omega) (hz.trans (by omega)) hb ez]

variable [DecidableEq ι] [Fact p.Prime]

theorem line_lift_full (hpe : p ∣ e) (hm : 0 ≤ M) (he : 200*M < e)
    (a : ι → ZMod p) (ha : ∀ i ∈ S, a i ≠ 0) (hs : 2*p-1 ≤ S.card)
    (c : ι → ZMod e) (f : Finset ι → ℤ)
    (hf : ∀ I ⊆ S, ∑ i ∈ I, a i = 0 → |f I| ≤ M ∧ (f I : ZMod e) = ∑ i ∈ I, c i) :
    ∃ (χ : ZMod p →+ ZMod e) (x : ι → ℤ), (∀ i ∈ S, (x i : ZMod e) = c i - χ (a i)) ∧
      (∀ i ∈ S, |x i| ≤ 34*M) ∧ ∀ I ⊆ S, ∑ i ∈ I, a i = 0 → f I = ∑ i ∈ I, x i := by
  obtain ⟨B,C,j,hj,hB,hC,hBC,hjB,hjC,hb,hc⟩ := cyclic_partition (p := p) S hs
  obtain ⟨F, m⟩ := line_model (M := M) (c := c) hB hC hBC hj hjB hjC
    (cyclic_cover a B (fun i h => ha i (hB h)) hb.ge)
    (cyclic_cover a C (fun i h => ha i (hC h)) hc.ge)
    (fun I hi hz => ⟨f I, hf I hi hz⟩)
  obtain ⟨χ, H, h0, hH, hstep⟩ := cyclic_primitive hpe (a j) (ha j hj) (c j) F m.zero m.step
  have lip := m.lipschitz hm (by omega) ha hB hC hBC hb hc hj χ H hH
    (fun t => (hstep t).trans (by omega))
  let K := fun t => -H (-t)
  have k0 : K 0 = 0 := by simp [K, h0]
  have klip (i) (hi : i ∈ S) (t) : |K (t+a i) - K t| ≤ 32*M := by
    simpa only [K, neg_sub_neg, show -(t+a i) + a i = -t by ring] using lip i hi (-(t+a i))
  have single (i : ι) : ∃ z : ℤ, |z| ≤ 34*M ∧ (i ∈ S → (z : ZMod e) = c i - χ (a i)) := by
    by_cases hi : i ∈ S
    · have hsi := singleton_subset_iff.mpr hi
      by_cases hic : i ∈ C
      · obtain ⟨w, hw, ew⟩ := m.other _ hsi (hBC.symm.mono_left (singleton_subset_iff.mpr hic))
        simp only [sum_singleton] at ew
        have hh := klip i hi 0
        rw [zero_add, k0, sub_zero] at hh
        refine ⟨w + K (a i), (abs_add_le _ _).trans (by omega), fun _ => ?_⟩
        simp only [K, Int.cast_add, ew, Int.cast_neg, hH, map_neg]
        ring
      obtain ⟨w, hw, ew⟩ := m.approx _ hsi (by simpa using hic)
      simp only [sum_singleton] at ew
      have hh := lip i hi 0
      rw [zero_add, h0, sub_zero] at hh
      refine ⟨w + H (a i), (abs_add_le _ _).trans (by omega), fun _ => ?_⟩
      rw [Int.cast_add, ew, hH]
      ring
    exact ⟨0, by rw [abs_zero]; omega, fun h => (hi h).elim⟩
  choose x hx ex using single
  have xsum (I : Finset ι) (hi : I ⊆ S) :
      ((∑ i ∈ I, x i : ℤ) : ZMod e) = (∑ i ∈ I, c i) - χ (∑ i ∈ I, a i) := by
    rw [Int.cast_sum, sum_congr rfl (fun i h => ex i (hi h)), sum_sub_distrib, ← map_sum]
  refine ⟨χ, fun i => x i, fun i hi => ex i hi, fun i _ => hx i, ?_⟩
  intro I hi hz
  have h1 := tube hm he a x (S := S) (fun i _ => hx i) H h0 lip (I ∩ B)
    (inter_subset_left.trans hi) (by
      intro V hv
      have hs := hv.trans (inter_subset_left.trans hi)
      obtain ⟨z,hz',ez⟩ := m.approx V hs (hBC.mono_left (hv.trans inter_subset_right))
      refine ⟨z, hz', ?_⟩
      rw [Int.cast_sub, xsum V hs, hH, ez]
      ring)
  have h2 := tube hm he a x (S := S) (fun i _ => hx i) K k0 klip (I \ B)
    (sdiff_subset.trans hi) (by
      intro V hv
      have hs := hv.trans (sdiff_subset.trans hi)
      obtain ⟨z,hz',ez⟩ := m.other V hs (disjoint_sdiff.symm.mono_left hv)
      refine ⟨z, hz'.trans (by omega), ?_⟩
      simp only [K, Int.cast_sub, Int.cast_neg, xsum V hs, hH, ez, map_neg]
      ring)
  obtain ⟨hb', he'⟩ := hf I hi hz
  apply small_unique (M := 4*M) (e := e) (by omega) (hb'.trans (by omega))
  · have hy := (sum_inter_add_sum_sdiff I B a).trans hz
    unfold K at h2
    rw [← eq_neg_of_add_eq_zero_left hy] at h2
    rw [← sum_inter_add_sum_sdiff I B x, abs_le]
    have := abs_le.mp h1
    have := abs_le.mp h2
    omega
  rw [he', xsum I hi, hz, map_zero, sub_zero]

theorem line_lift (hpe : p ∣ e) (hm : 0 ≤ M) (he : 200*M < e)
    (a : ι → ZMod p) (ha : ∀ i ∈ S, a i ≠ 0) (hs : 2*p-1 ≤ S.card)
    (c : ι → ZMod e) (f : Finset ι → ℤ)
    (hf : ∀ I ⊆ S, ∑ i ∈ I, a i = 0 → |f I| ≤ M ∧ (f I : ZMod e) = ∑ i ∈ I, c i) :
    ∃ x : ι → ℤ, ∀ I ⊆ S, ∑ i ∈ I, a i = 0 → f I = ∑ i ∈ I, x i := by
  obtain ⟨_, x, _, _, h⟩ := line_lift_full hpe hm he a ha hs c f hf
  exact ⟨x, h⟩

end RankThree
