module

public import IntervalCubes.PaperIndex

@[expose] public section

namespace IntervalCubes

/-- Quantitative bound (1) for proper three-cubes. -/
theorem supersaturation (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hK : 10^12 ≤ record A N) :
    (1 / 10^6 : ℝ) * (record A N)^3 < (cubes A).card := by
  by_contra! hP
  obtain ⟨T,H,M,W,C⟩ := make_window N A hA hK hP
  exact contradiction_of_window W C

/-- The size bound including its error term for sets containing cubes. -/
theorem size_bound (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    (A.card : ℝ) ≤ 2 * N / 3 + 10^12 + 100 * (cubes A).card ^ (1 / 3 : ℝ) := by
  have hN : excess A N ≤ record A N :=
    Finset.le_sup' _ (Finset.mem_range.mpr (Nat.lt_succ_self N))
  change ((A ∩ Finset.Icc 1 N).card : ℝ) - 2 * N / 3 ≤ record A N at hN
  rw [Finset.inter_eq_left.mpr hA] at hN
  let p := ((cubes A).card : ℝ)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hr := Real.rpow_nonneg hp (1/3 : ℝ)
  change (A.card : ℝ) ≤ 2 * N / 3 + 10^12 + 100 * p ^ (1/3 : ℝ)
  by_cases hK : 10^12 ≤ record A N
  · have h := supersaturation N A hA hK
    change 1 / 10^6 * (record A N)^3 < p at h
    have he : (p ^ (1/3 : ℝ))^3 = p := by
      rw [← Real.rpow_mul_natCast hp]
      norm_num
    have hb : record A N ≤ 100 * p ^ (1/3 : ℝ) := by
      apply (pow_le_pow_iff_left₀ (by linarith : 0 ≤ record A N)
        (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
      rw [mul_pow,he]
      linarith
    linarith
  · linarith

/-- The terminal interval gives the sharp leading density. -/
theorem sharp (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = N - N / 3 ∧ cubes A = ∅ := by
  refine ⟨Finset.Icc (N/3 + 1) N, ?_, ?_, ?_⟩
  · exact Finset.Icc_subset_Icc (by omega) le_rfl
  · rw [Nat.card_Icc]
    omega
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y,z⟩ h
    simp only [cubes,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at h
    omega

end IntervalCubes
