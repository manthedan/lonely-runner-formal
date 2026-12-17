module

public import RankThree.TargetStep
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Integer lifting on all specified fibers of a line. The reflected
primitive is based at the desired target for the complementary block. -/

public section
namespace RankThree
open Finset

variable {ι : Type} [DecidableEq ι] {p e : ℕ} [Fact p.Prime] {M : ℤ} {S : Finset ι}

/-- Normalize a family of modular labels by a character. Every target
fiber then has its own bounded interval for the sums of integer labels. -/
theorem target_lift (hpe : p ∣ e) (hm : 0 ≤ M) (he : 200*M < e)
    (T : Finset (ZMod p)) (a : ι → ZMod p) (c : ι → ZMod e) (b : ZMod p → ZMod e)
    (ha : ∀ i ∈ S, a i ≠ 0) (hs : p+1 ≤ S.card) (ht : 2*p ≤ S.card + T.card) (ht0 : 0 ∈ T)
    (h : ∀ I ⊆ S, (∑ i ∈ I, a i) ∈ T →
      ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = (∑ i ∈ I, c i) - b (∑ i ∈ I, a i)) :
    ∃ (χ : ZMod p →+ ZMod e) (x : ι → ℤ) (H : ZMod p → ℤ),
      (∀ i ∈ S, (x i : ZMod e) = c i - χ (a i)) ∧
      ∀ U ⊆ S, (∑ i ∈ U, a i) ∈ T → |(∑ i ∈ U, x i) - H (∑ i ∈ U, a i)| ≤ 6*M := by
  obtain ⟨B,C,j,hj,hB,hC,hBC,hb,hc,F,m⟩ := target_model T a c b M ha hs ht ⟨0, ht0⟩ h
  obtain ⟨χ, H, h0, hH, hstep⟩ := cyclic_primitive hpe (a j) (ha j hj) (c j) F m.zero m.step
  have lip := m.lipschitz hm (by omega) ha hB hC hBC hb (by omega) hj ⟨0, ht0⟩ χ H hH
    (fun t => (hstep t).trans (by omega))
  let K := fun t s => H t - H (t-s)
  have k0 (t) : K t 0 = 0 := by simp [K]
  have klip (t) (i) (hi : i ∈ S) (s) : |K t (s+a i) - K t s| ≤ 32*M := by
    unfold K
    rw [sub_sub_sub_cancel_left]
    simpa only [show t-(s+a i) + a i = t-s by ring] using lip i hi (t-(s+a i))
  have single (i : ι) : ∃ z : ℤ, |z| ≤ 34*M ∧ (i ∈ S → (z : ZMod e) = c i - χ (a i)) := by
    by_cases hi : i ∈ S
    · have hsi := singleton_subset_iff.mpr hi
      by_cases hic : i ∈ C
      · obtain ⟨w, hw, ew⟩ := m.reflected _ hsi (hBC.symm.mono_left (singleton_subset_iff.mpr hic)) 0 ht0
        simp only [sum_singleton] at ew
        have hh := klip 0 i hi 0
        rw [zero_add, k0, sub_zero] at hh
        refine ⟨w + K 0 (a i), (abs_add_le _ _).trans (by omega), fun _ => ?_⟩
        simp only [K, Int.cast_add, ew, Int.cast_sub, hH, map_sub]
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
  refine ⟨χ, x, H, fun i hi => ex i hi, ?_⟩
  intro I hi htI
  let t := ∑ i ∈ I, a i
  have h1 := tube hm he a x (S := S) (fun i _ => hx i) H h0 lip (I ∩ B)
    (inter_subset_left.trans hi) (by
      intro V hv
      have hs := hv.trans (inter_subset_left.trans hi)
      obtain ⟨z,hz',ez⟩ := m.approx V hs (hBC.mono_left (hv.trans inter_subset_right))
      refine ⟨z, hz', ?_⟩
      rw [Int.cast_sub, xsum V hs, hH, ez]
      ring)
  have h2 := tube hm he a x (S := S) (fun i _ => hx i) (K t) (k0 t) (klip t) (I \ B)
    (sdiff_subset.trans hi) (by
      intro V hv
      have hs := hv.trans (sdiff_subset.trans hi)
      obtain ⟨z,hz',ez⟩ := m.reflected V hs (sdiff_disjoint.mono_left hv) t htI
      refine ⟨z, hz', ?_⟩
      simp only [K, Int.cast_sub, xsum V hs, hH, ez, map_sub]
      ring)
  have hy : t - (∑ i ∈ I \ B, a i) = ∑ i ∈ I ∩ B, a i :=
    (eq_sub_iff_add_eq.mpr (sum_inter_add_sum_sdiff I B a)).symm
  unfold K at h2
  rw [hy] at h2
  rw [← sum_inter_add_sum_sdiff I B x, abs_le]
  have := abs_le.mp h1
  have := abs_le.mp h2
  unfold t at *
  omega

end RankThree
