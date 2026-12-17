module

public import IntervalCubes.FourierDetector
public import IntervalCubes.FourierGrid

/-! A common short interval for frequencies attached to odd totals. -/

@[expose] public section
open Finset
namespace IntervalCubes

variable {A : Finset ℕ} {K : ℝ} {T H : ℕ} {M : Finset ℕ}

namespace Fourier

lemma missing_card (W : Window A K T H M) :
    (((Icc 1 T) \ A).card : ℝ) = T / 3 - K := by
  have he := card_sdiff_add_card_inter (Icc 1 T) A
  rw [Nat.card_Icc, Nat.add_sub_cancel, inter_comm] at he
  have hp := W.peak
  unfold excess at hp
  have he' := congrArg Nat.cast (α := ℕ) (β := ℝ) he
  push_cast at he'
  linarith

lemma missing_arc {m d u : ℕ} (W : Window A K T H M)
    (hm : m ∈ M) (D : Model A K m d u) (hd : K / 100 < (d : ℝ)) :
    0.33 * T ≤ G ((Icc 1 T) \ A) (u / (d : ℝ)) := by
  let B := Icc 1 T \ A
  have hs : B.filter (arc d u) ⊆ (band m d u \ link A m) ∪ Icc m T := by
    intro v hv
    obtain ⟨hv', hvu⟩ := mem_filter.mp hv
    obtain ⟨hvT, hva⟩ := mem_sdiff.mp hv'
    obtain ⟨hl, hu⟩ := mem_Icc.mp hvT
    rcases lt_or_ge v m with h | h
    · refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,h⟩,hvu⟩, ?_⟩)
      intro h'
      exact hva (mem_filter.mp h').2.1
    · exact mem_union_right _ (mem_Icc.mpr ⟨h, hu⟩)
  obtain ⟨hmH, hmT⟩ := W.near m hm
  have hcard := (card_le_card hs).trans (card_union_le ..)
  have he : (B.filter (arc d u)).card ≤ (band m d u \ link A m).card + H := by
    rw [Nat.card_Icc] at hcard
    omega
  have he' : ((B.filter (arc d u)).card : ℝ) ≤ ((band m d u \ link A m).card : ℝ) + H :=
    by exact_mod_cast he
  have hq : 10^10 * ((m / d : ℕ) : ℝ) ≤ T := by
    have h₁ : (10 : ℝ)^10 ≤ d := by linarith [W.big]
    have h₂ : (d : ℝ) * ((m / d : ℕ) : ℝ) ≤ T := by
      exact_mod_cast (Nat.mul_div_cancel' D.dvd).le.trans hmT
    exact (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)).trans h₂
  refine le_trans ?_ (detector (u := u) B (show 0 < d by have := D.order; omega))
  have hb : (B.card : ℝ) = T / 3 - K := missing_card W
  linarith only [hb, he', D.holes, D.large, W.lo, hq, W.big]

end Fourier

open IntervalCubes.Fourier

/-- We estimate the three harmonics separately, which allows at most 2100 cells. -/
theorem cluster (W : Window A K T H M) (d u : ℕ → ℕ)
    (D : ∀ m ∈ M, Model A K m (d m) (u m))
    (large : ∀ m ∈ M, Odd m → K / 100 < (d m : ℝ)) :
    ∃ (β : ℝ) (B : Finset ℕ), (H : ℝ) / 14000 ≤ B.card ∧ ∀ m ∈ B,
      m ∈ M ∧ Odd m ∧ β ≤ freq d u m ∧ freq d u m ≤ β + 1 / (3 * T : ℝ) := by
  let U := M.filter Odd
  let b := fun m => grid T (freq d u m)
  have hT : 0 < (T : ℝ) := by linarith [W.big, W.top]
  have ho : 0.15 * (H : ℝ) ≤ U.card := W.odds
  have hu : U.Nonempty := by
    apply card_pos.mp
    have h : (0 : ℝ) < U.card := by linarith [W.big, W.hi]
    exact_mod_cast h
  have hcard : ((U.image b).card : ℝ) ≤ 2100 := by
    refine cells_bound (U := U) hT (B := Icc 1 T \ A) sdiff_subset ?_ (freq d u) ?_
    · rw [missing_card W]; linarith [W.big]
    · intro m hm
      obtain ⟨hm', ho'⟩ := mem_filter.mp hm
      refine ⟨by unfold freq; positivity, ?_, missing_arc W hm' (D m hm') (large m hm' ho')⟩
      have hdm : (0 : ℝ) < d m := by
        have := (D m hm').order
        positivity
      rw [freq, div_lt_iff₀ hdm, one_mul]
      exact_mod_cast (D m hm').lt
  have hmul : (U.image b).card • ((H : ℝ) / 14000) ≤ (U.card : ℝ) := by
    rw [nsmul_eq_mul]
    linarith only [ho, mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α := ℝ) H)]
  obtain ⟨k, -, hk⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := U) (f := b) (fun _ hm => mem_image_of_mem _ hm) (hu.image b) hmul
  refine ⟨point T k, U.filter (fun m => b m = k), hk, ?_⟩
  intro m hm
  obtain ⟨hm', rfl⟩ := mem_filter.mp hm
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hm'
  have hcell := grid_cell hT (show 0 ≤ freq d u m by unfold freq; positivity)
  rw [point_succ] at hcell
  exact ⟨h₁, h₂, hcell⟩

end IntervalCubes
