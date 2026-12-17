module

public import IntervalCubes.RecDelete

/-! A maximizing prefix gives many occupied totals with few proper cubes.
Only the count of odd totals is restricted by parity at this point. -/

@[expose] public section

namespace IntervalCubes

open Finset

namespace Rec

variable {A : Finset ℕ} {K : ℝ} {T H : ℕ}

lemma prefix_card (A : Finset ℕ) (m T : ℕ) :
    #(A ∩ Icc 1 T) ≤ #(A ∩ Icc 1 m) + #(A ∩ Ioc m T) := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  simp only [subset_iff, mem_inter, mem_union, mem_Icc, mem_Ioc]
  grind

lemma top_le (hp : excess A T = K) : 3 * K ≤ T := by
  have h : (#(A ∩ Icc 1 T) : ℝ) ≤ T := by
    exact_mod_cast (card_le_card inter_subset_right).trans
      (show #(Icc 1 T) ≤ T by rw [Nat.card_Icc]; omega)
  unfold excess at hp
  linarith

lemma layer_loss (D : Finset ℕ) (hK : 10^12 ≤ K)
    (hP : (#(cubes A) : ℝ) ≤ 1 / 10^6 * K^3)
    (hD : ∀ m ∈ D, 0.001 * K^2 < #(layer A m)) :
    (#D : ℝ) ≤ 0.001 * K := by
  have h : (#D : ℝ) * (0.001 * K^2) ≤ #(cubes A) := by
    calc
      _ = ∑ _m ∈ D, 0.001 * K^2 := by simp
      _ ≤ ∑ m ∈ D, (#(layer A m) : ℝ) := sum_le_sum fun m hm => (hD _ hm).le
      _ ≤ _ := by
        exact_mod_cast (sum_card_fiberwise_eq_card_filter (cubes A) D total).le.trans
          (card_filter_le ..)
  apply le_of_mul_le_mul_right _ (show 0 < 0.001 * K^2 by
    have : 0 < K := by linarith
    positivity)
  linarith

lemma odds_lower (M : Finset ℕ) (near : ∀ m ∈ M, T < m + H ∧ m ≤ T) :
    2 * #M ≤ 2 * #(M.filter Odd) + H + 3 := by
  have h : #(M.filter fun m => ¬Odd m) ≤ #(Icc ((T-H)/2) (T/2)) := by
    apply card_le_card_of_injOn (fun m => m / 2)
    · intro m hm
      have := near m (mem_filter.mp hm).1
      change m / 2 ∈ Icc _ _
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · simp only [Set.InjOn, mem_coe, mem_filter, Nat.not_odd_iff]
      omega
  rw [Nat.card_Icc] at h
  have h' := card_filter_add_card_filter_not (s := M) Odd
  omega

lemma dense_link (hp : excess A T = K) (hK : 10^12 ≤ K) (hh : 10 * (H : ℝ) ≤ K)
    {m : ℕ} (hn : T < m + H ∧ m ≤ T) (hm : 0 < m) :
    (m : ℝ) / 3 + 1.9 * K < #(link A m) := by
  have h₁ : (#(A ∩ Icc 1 T) : ℝ) ≤ (#(A ∩ Icc 1 m) : ℝ) + (T - (m : ℝ)) := by
    have h₂ := (prefix_card A m T).trans (Nat.add_le_add_left (card_le_card inter_subset_right) _)
    rw [Nat.card_Ioc] at h₂
    have hh : (#(A ∩ Icc 1 T) : ℝ) + m ≤ (#(A ∩ Icc 1 m) : ℝ) + T := by
      exact_mod_cast (show #(A ∩ Icc 1 T) + m ≤ #(A ∩ Icc 1 m) + T by omega)
    linarith
  have h₂ : 2 * (#(A ∩ Icc 1 m) : ℝ) ≤ (#(link A m) : ℝ) + m + 1 := by
    exact_mod_cast link_lower (A := A) hm
  have h₃ : (T : ℝ) < (m : ℝ) + H := by exact_mod_cast hn.1
  unfold excess at hp
  linarith

end Rec

open Rec

theorem make_window (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hK : 10^12 ≤ record A N)
    (hP : ((cubes A).card : ℝ) ≤ 1/10^6 * (record A N)^3) :
    ∃ T H M, Window A (record A N) T H M ∧ ∀ m ∈ M, Clean A (record A N) m := by
  set K := record A N
  obtain ⟨T,hT,he⟩ := exists_mem_eq_sup' (s := range (N+1)) (by simp) (excess A)
  have hp : excess A T = K := he.symm
  have ht := top_le hp
  let H := ⌊K / 10⌋₊
  have hlo : 10 * (H : ℝ) ≤ K := by
    have h : (H : ℝ) ≤ K / 10 := Nat.floor_le (by linarith)
    linarith
  have hhi : K ≤ 10.01 * H := by
    have h : K / 10 < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hht : H ≤ T := by exact_mod_cast (show (H : ℝ) ≤ T by linarith)
  let W := A ∩ Ioc (T-H) T
  have hw : 2 * (H : ℝ) / 3 ≤ #W := by
    have ha : excess A (T-H) ≤ K := by
      apply le_sup' (s := range (N+1)) (excess A)
      exact mem_range.mpr (by have := mem_range.mp hT; omega)
    unfold excess at hp ha
    rw [Nat.cast_sub hht] at ha
    have h : (#(A ∩ Icc 1 T) : ℝ) ≤ (#(A ∩ Icc 1 (T-H)) : ℝ) + #W := by
      exact_mod_cast prefix_card A (T-H) T
    linarith
  let M := W.filter fun m => (#(layer A m) : ℝ) ≤ 0.001 * K^2
  have hM : 2 * (H : ℝ) / 3 - 0.001 * K ≤ #M := by
    have hl := layer_loss (A := A) (W \ M) hK hP (by
      intro m hm
      obtain ⟨hw,hn⟩ := mem_sdiff.mp hm
      exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hw,h⟩))
    have he : (#(W \ M) : ℝ) + #M = #W := by
      exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ W)
    linarith
  have hn : ∀ m ∈ M, T < m + H ∧ m ≤ T := by
    intro m hm
    obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_inter.mp (mem_filter.mp hm).1).2
    omega
  have ho : 2 * (#M : ℝ) ≤ 2 * (#(M.filter Odd) : ℝ) + H + 3 := by
    exact_mod_cast odds_lower M hn
  refine ⟨T,H,M,⟨hK,ht,hlo,hhi,hp,hn,by linarith,by linarith⟩,?_⟩
  intro m hm
  have ha := (mem_inter.mp (mem_filter.mp hm).1).1
  have hmpos : 0 < m := (mem_Icc.mp (hA ha)).1
  have : NeZero m := ⟨hmpos.ne'⟩
  exact clean_link ha hK (mem_filter.mp hm).2 (dense_link hp hK hlo (hn _ hm) hmpos)

end IntervalCubes
