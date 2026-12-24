module

public import Paper2UniformShift.Crowd
import Mathlib.Tactic

/-! # Moving an event along the branches

An event at the present time is compared with an event at the times at which the displacement to the
present successor has other values. The section also collects the exceptional events of the proof of the
uniform separation, with their probabilities. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

variable {k : ℕ} {v : Fin k → ℤ} {α : Fin k → ℝ}

/-- **Transport.** Whenever `Src i t` holds, `F i` holds for a set of displacements of measure at least
`c` along the branch of the successor. Then `Src` is at most `2 / c` times as likely as `F`. -/
theorem prob_transport (hv : Function.Injective v) (hk : 2 ≤ k) {Src F : Fin k → ℝ → Prop} {c : ℝ}
    (hc : 0 < c) (hF : ∀ i, Measurable (F i)) (hFp : ∀ i t, F i (t + 1) ↔ F i t)
    (h : ∀ i t, Src i t → ∃ L, L ≠ i ∧ Succ v α i L t ∧ gp v α i L t < 2 ∧ ENNReal.ofReal c ≤
      volume {y | y ∈ Ioo 0 2 ∧ Succ v α i L (jt v α y i L t) ∧ F i (jt v α y i L t)}) :
    prob Src ≤ ENNReal.ofReal (2 / c) * prob F := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set G : Fin k → Fin k → ℝ → Prop := fun i L t => gp v α i L t < 2 ∧ ENNReal.ofReal c ≤
      volume {y | y ∈ Ioo 0 2 ∧ Succ v α i L (jt v α y i L t) ∧ F i (jt v α y i L t)} with hG
  have mG : ∀ i L, Measurable (G i L) := by
    intro i L
    refine (measurable_lt (measurable_gp i L) measurable_const).and
      (measurableSet_setOfPred.1 (measurableSet_le measurable_const ?_))
    have h1 : Measurable fun q : ℝ × ℝ => jt v α q.2 i L q.1 := by unfold jt; fun_prop
    have h2 : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ioo 0 2 ∧ Succ v α i L (jt v α q.2 i L q.1) ∧
        F i (jt v α q.2 i L q.1)} :=
      (measurable_snd (measurableSet_Ioo (a := (0 : ℝ)) (b := 2))).inter
        ((h1 (measurableSet_succ i L)).inter (h1 (measurableSet_setOfPred.2 (hF i))))
    exact measurable_measure_prodMk_left h2
  have hGp : ∀ i L t, G i L (t + 1) ↔ G i L t := fun i L t => by
    simp only [hG, gp_add_one, jt_add_one, succ_add_one, hFp]
  have h1 : ∀ e : Fin k × Fin k, e.1 ≠ e.2 → ∀ n,
      ∫⁻ x in Ico (0 : ℝ) k, chi (Succ v α e.1 e.2 (br v α e.1 e.2 n x)) *
        chi (G e.1 e.2 (br v α e.1 e.2 n x)) ≤ ENNReal.ofReal (2 / c) *
      ∫⁻ x in Ico (0 : ℝ) k, chi (Succ v α e.1 e.2 (br v α e.1 e.2 n x)) *
        chi (F e.1 (br v α e.1 e.2 n x)) := by
    intro e he n
    set K : Set ℝ := {y | y ∈ Ioo 0 2 ∧ Succ v α e.1 e.2 (br v α e.1 e.2 n y) ∧
      F e.1 (br v α e.1 e.2 n y)} with hK
    have mK : MeasurableSet K := measurableSet_Ioo.inter
      (((measurable_br e.1 e.2 n) (measurableSet_succ e.1 e.2)).inter
        ((measurable_br e.1 e.2 n) (measurableSet_setOfPred.2 (hF e.1))))
    by_cases hcK : ENNReal.ofReal c ≤ volume K
    · calc _ ≤ ∫⁻ x in Ico (0 : ℝ) k, (Ico (0 : ℝ) 2).indicator 1 x := by
            refine setLIntegral_mono' measurableSet_Ico fun x hx => ?_
            by_cases h2 : x < 2
            · rw [indicator_of_mem (⟨hx.1, h2⟩ : x ∈ Ico 0 2)]
              exact mul_le_one (chi_le_one _) (chi_le_one _)
            · rw [chi_false (P := G _ _ _), mul_zero]
              · exact zero_le
              · rintro ⟨h3, -⟩
                rw [gp_br hv he n hx] at h3
                exact h2 h3
        _ ≤ ENNReal.ofReal 2 := by
            refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
            rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, sub_zero]
        _ = ENNReal.ofReal (2 / c) * ENNReal.ofReal c := by
            rw [← ofReal_mul (by positivity), div_mul_cancel₀ _ hc.ne']
        _ ≤ ENNReal.ofReal (2 / c) * volume K := by gcongr
        _ ≤ _ := by
            gcongr
            rw [← lintegral_indicator_one mK, ← lintegral_indicator measurableSet_Ico]
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ K
            · rw [indicator_of_mem hx, indicator_of_mem
                (⟨hx.1.1.le, by linarith [hx.1.2]⟩ : x ∈ Ico (0 : ℝ) k), chi_true hx.2.1,
                chi_true hx.2.2, mul_one]; rfl
            · rw [indicator_of_notMem hx]; exact zero_le
    · refine le_trans (le_of_eq ?_) zero_le
      rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ico fun x hx => ?_, lintegral_zero]
      refine mul_eq_zero_of_right _ (chi_false ?_)
      rintro ⟨-, h3⟩
      simp only [jt_br hv he n hx] at h3
      exact hcK h3
  have mF' : ∀ i j : Fin k, Measurable (fun t => F i t) := fun i _ => hF i
  calc prob Src ≤ prob (fun i t => ∃ L, L ≠ i ∧ Succ v α i L t ∧ G i L t) :=
        prob_mono (.of_forall fun t i hs => h i t hs)
    _ = mean fun i L t => chi (Succ v α i L t) * chi (G i L t) := (mean_succ_back mG).symm
    _ ≤ ENNReal.ofReal (2 / c) * mean fun i L t => chi (Succ v α i L t) * chi (F i t) := by
        rw [mean_branch (α := α) hv fun i j t => by simp only [succ_add_one, hGp],
          mean_branch (α := α) hv fun i j t => by simp only [succ_add_one, hFp],
          mul_left_comm (ENNReal.ofReal (2 / c))]
        refine mul_le_mul_right ?_ _
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases he : e.1 = e.2
        · rw [chi_false (not_not.2 he), zero_mul]; exact zero_le
        rw [mul_left_comm (ENNReal.ofReal (2 / c))]
        refine mul_le_mul_right ?_ _
        rw [mul_left_comm (ENNReal.ofReal (2 / c))]
        refine mul_le_mul_right ?_ _
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun n _ => h1 e he n
    _ = ENNReal.ofReal (2 / c) * prob (fun i t => ∃ j, j ≠ i ∧ Succ v α i j t ∧ F i t) := by
        rw [mean_succ_back mF']
    _ ≤ _ := by
        gcongr
        exact prob_mono (.of_forall fun t i ⟨_, _, _, h2⟩ => h2)

/-! ### Exceptional events -/

/-- All gaps are at most `2 + ρ`. -/
def Tight (v : Fin k → ℤ) (α : Fin k → ℝ) (ρ : ℝ) : Prop :=
  ∀ i j t, i ≠ j → Succ v α i j t → gp v α i j t ≤ 2 + ρ

theorem Tight.reverse {ρ : ℝ} (h : Tight v α ρ) : Tight v (fun a => -α a) ρ := fun i j t hij hs => by
  rw [gp_reverse]
  exact h j i (-t) hij.symm (succ_reverse.1 hs)

/-- Runner `i` has a predecessor and a successor, at distance less than `2`, and both pairs are
persistent. -/
def Fine (v : Fin k → ℤ) (α : Fin k → ℝ) (ε : ℝ) (i : Fin k) (t : ℝ) : Prop :=
  (∃ J, J ≠ i ∧ Succ v α J i t ∧ gp v α J i t < 2 ∧ ¬Bad v α ε J i t) ∧
    ∃ L, L ≠ i ∧ Succ v α i L t ∧ gp v α i L t < 2 ∧ ¬Bad v α ε i L t

theorem measurable_fine (ε : ℝ) (i : Fin k) : Measurable (Fine v α ε i) :=
  (Measurable.exists fun J => measurable_const.and ((measurable_succ J i).and
    ((measurable_lt (measurable_gp J i) measurable_const).and (measurable_bad ε J i).not))).and
  (Measurable.exists fun L => measurable_const.and ((measurable_succ i L).and
    ((measurable_lt (measurable_gp i L) measurable_const).and (measurable_bad ε i L).not)))

theorem fine_add_one (ε : ℝ) (i : Fin k) (t : ℝ) : Fine v α ε i (t + 1) ↔ Fine v α ε i t := by
  simp only [Fine, succ_add_one, gp_add_one, bad_add_one]

theorem prob_not_fine_le (hv : Function.Injective v) (hk : 3 ≤ k) {κ ε : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hT : Tight v α (κ ^ 6)) :
    prob (fun i t => ¬Fine v α ε i t) ≤ ENNReal.ofReal (2 * (κ ^ 6 + 230 * κ / ε)) := by
  have h1 := prob_bad_le hv hk hκ hκ1 hε hε1 hT
  have mP : ∀ i j : Fin k, Measurable fun t => 2 ≤ gp v α i j t ∨ Bad v α ε i j t := fun i j =>
    (measurable_le measurable_const (measurable_gp i j)).or (measurable_bad ε i j)
  have h2 : prob (fun j t => ∃ i, i ≠ j ∧ Succ v α i j t ∧ (2 ≤ gp v α i j t ∨ Bad v α ε i j t))
      ≤ ENNReal.ofReal (κ ^ 6 + 230 * κ / ε) := by
    rw [← mean_succ_front mP, mean_succ_back mP]; exact h1
  calc _ ≤ prob (fun i t => (∃ j, j ≠ i ∧ Succ v α i j t ∧ (2 ≤ gp v α i j t ∨ Bad v α ε i j t)) ∨
        ∃ j, j ≠ i ∧ Succ v α j i t ∧ (2 ≤ gp v α j i t ∨ Bad v α ε j i t)) := by
        refine prob_mono ((ae_reg (α := α) hv 0).mono fun t ht i hf => ?_)
        obtain ⟨m, hm⟩ := exists_ne_of_two_le (by omega : 2 ≤ k) i
        obtain ⟨J, hJ, hJs, -⟩ := exists_pred ht hm
        obtain ⟨L, hL, hLs, -⟩ := exists_succ ht hm
        by_contra hcon
        push Not at hcon
        exact hf ⟨⟨J, hJ, hJs, hcon.2 J hJ hJs⟩, L, hL, hLs, hcon.1 L hL hLs⟩
    _ ≤ _ := (prob_or_le _ _).trans (add_le_add h1 h2)
    _ = _ := by
        rw [← ofReal_add (by positivity) (by positivity)]; congr 1; ring

theorem prob_near_le' (hv : Function.Injective v) (S S' : Finset (Fin k)) (a b : ℝ) :
    prob (fun i t => i ∈ S ∧ ∃ m ∈ S', m ≠ i ∧ gp v α m i t ∈ Icc a b)
      ≤ ENNReal.ofReal (S.card / k * (S'.card / k) * (b - a)) := by
  have h := prob_near_le (v := fun a => -v a) (α := fun a => -α a)
    (fun i j h => hv (neg_injective h)) S S' a b
  simpa only [gp_reflect] using h

/-- One of the two gaps next to runner `i` is within `a` of `0` or `2`. -/
def Edge (v : Fin k → ℤ) (α : Fin k → ℝ) (a : ℝ) (i : Fin k) (t : ℝ) : Prop :=
  ∃ m, m ≠ i ∧ ((gp v α i m t ∈ Icc 0 a ∨ gp v α i m t ∈ Icc (2 - a) 2) ∨
    gp v α m i t ∈ Icc 0 a ∨ gp v α m i t ∈ Icc (2 - a) 2)

theorem measurable_gp_mem (i j : Fin k) (a b : ℝ) : Measurable fun t => gp v α i j t ∈ Icc a b :=
  (measurable_le measurable_const (measurable_gp i j)).and
    (measurable_le (measurable_gp i j) measurable_const)

theorem measurable_edge (a : ℝ) (i : Fin k) : Measurable (Edge v α a i) :=
  Measurable.exists fun m => measurable_const.and
    (((measurable_gp_mem i m _ _).or (measurable_gp_mem i m _ _)).or
      ((measurable_gp_mem m i _ _).or (measurable_gp_mem m i _ _)))

theorem edge_add_one (a : ℝ) (i : Fin k) (t : ℝ) : Edge v α a i (t + 1) ↔ Edge v α a i t := by
  simp only [Edge, gp_add_one]

theorem prob_edge_le (hv : Function.Injective v) (S : Finset (Fin k)) {a : ℝ} (ha : 0 ≤ a) :
    prob (fun i t => i ∈ S ∧ Edge v α a i t) ≤ ENNReal.ofReal (4 * (S.card / k * a)) := by
  have hc : ((Finset.univ : Finset (Fin k)).card : ℝ) / k ≤ 1 := by
    rw [Finset.card_univ, Fintype.card_fin]; exact div_self_le_one _
  have hc0 : 0 ≤ ((Finset.univ : Finset (Fin k)).card : ℝ) / k := by positivity
  have h0 : ∀ x y : ℝ, y - x = a → ENNReal.ofReal (S.card / k *
      ((Finset.univ : Finset (Fin k)).card / k) * (y - x)) ≤ ENNReal.ofReal (S.card / k * a) := by
    intro x y hxy
    rw [hxy]
    refine ofReal_le_ofReal ?_
    calc _ ≤ (S.card / k : ℝ) * 1 * a := by gcongr
      _ = _ := by ring
  have h1 := (prob_near_le (α := α) hv S Finset.univ 0 a).trans (h0 0 a (by ring))
  have h2 := (prob_near_le (α := α) hv S Finset.univ (2 - a) 2).trans (h0 _ _ (by ring))
  have h3 := (prob_near_le' (α := α) hv S Finset.univ 0 a).trans (h0 0 a (by ring))
  have h4 := (prob_near_le' (α := α) hv S Finset.univ (2 - a) 2).trans (h0 _ _ (by ring))
  have hp : 0 ≤ (S.card / k * a : ℝ) := by positivity
  calc _ ≤ prob (fun i t =>
        ((i ∈ S ∧ ∃ m ∈ Finset.univ, m ≠ i ∧ gp v α i m t ∈ Icc 0 a) ∨
          (i ∈ S ∧ ∃ m ∈ Finset.univ, m ≠ i ∧ gp v α i m t ∈ Icc (2 - a) 2)) ∨
        ((i ∈ S ∧ ∃ m ∈ Finset.univ, m ≠ i ∧ gp v α m i t ∈ Icc 0 a) ∨
          (i ∈ S ∧ ∃ m ∈ Finset.univ, m ≠ i ∧ gp v α m i t ∈ Icc (2 - a) 2))) := by
        refine prob_mono (.of_forall fun t i ⟨hi, m, hm, h⟩ => ?_)
        rcases h with (h | h) | h | h
        · exact .inl (.inl ⟨hi, m, Finset.mem_univ m, hm, h⟩)
        · exact .inl (.inr ⟨hi, m, Finset.mem_univ m, hm, h⟩)
        · exact .inr (.inl ⟨hi, m, Finset.mem_univ m, hm, h⟩)
        · exact .inr (.inr ⟨hi, m, Finset.mem_univ m, hm, h⟩)
    _ ≤ (ENNReal.ofReal (S.card / k * a) + ENNReal.ofReal (S.card / k * a)) +
        (ENNReal.ofReal (S.card / k * a) + ENNReal.ofReal (S.card / k * a)) :=
        (prob_or_le _ _).trans (add_le_add ((prob_or_le _ _).trans (add_le_add h1 h2))
          ((prob_or_le _ _).trans (add_le_add h3 h4)))
    _ = _ := by
        rw [← ofReal_add hp hp, ← ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- The sum of the two gaps next to a runner is rarely close to `2`. -/
theorem prob_sum_near_le (hv : Function.Injective v) (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    prob (fun i t => ∃ J L, J ≠ i ∧ Succ v α J i t ∧
      gp v α J i t + gp v α i L t ∈ Icc (2 - δ) (2 + δ)) ≤ ENNReal.ofReal (2 * δ) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  calc _ ≤ prob (fun i t => ∃ J, J ≠ i ∧ Succ v α J i t ∧
        (J ∈ Finset.univ ∧ ∃ m ∈ Finset.univ, m ≠ J ∧ gp v α J m t ∈ Icc (2 - δ) (2 + δ))) := by
        refine prob_mono (.of_forall fun t i ⟨J, L, h1, h2, h3⟩ => ?_)
        have h4 := ((lift_gp (v := v) (α := α) J i t).add (lift_gp i L t)).eq_gp
          (by linarith [h3.1]) (by linarith [h3.2])
        refine ⟨J, h1, h2, Finset.mem_univ J, L, Finset.mem_univ L, ?_, h4 ▸ h3⟩
        rintro rfl
        have h5 : gp v α L L t = 0 := by rw [gp, disp_self, mul_zero]
        linarith [h3.1]
    _ ≤ _ := prob_prev_le _
    _ ≤ _ := prob_near_le hv _ _ _ _
    _ ≤ _ := by
        refine ofReal_le_ofReal ?_
        rw [Finset.card_univ, Fintype.card_fin, div_self (by linarith)]
        linarith

end Paper2
