module

public import CoprimeThirds.UniformLoads
public import CoprimeThirds.UniformRegularity

/-! # Removing sparse, irregular, exceptional and high-load edges -/

@[expose] public section
namespace CoprimeThirds.Removal
open Finset Finpartition SimpleGraph

variable {m : ℕ} [NeZero m] (G : SimpleGraph (ZMod m)) [DecidableRel G.Adj]
  (P : Finpartition (univ : Finset (ZMod m)))

private noncomputable def penalty (a : ℝ) (x y : ZMod m) : ℝ :=
  if 2*a ≤ (G.edgeDensity (P.part x) (P.part y) : ℝ) ∧ G.IsUniform a (P.part x) (P.part y)
  then 0 else edge G x y

private lemma penalty_bound (a : ℝ) (ha : 0 < a)
    (hr : (∑ S ∈ P.parts, ∑ T ∈ P.parts, irreg G a S T) ≤ a * (m:ℝ)^2) :
    ∑ x, ∑ y, penalty G P a x y ≤ 3*a*(m:ℝ)^2 := by
  rw [split_sum₂ P]
  have h : ∀ S ∈ P.parts, ∀ T ∈ P.parts, (∑ x ∈ S, ∑ y ∈ T, penalty G P a x y) ≤
      irreg G a S T + 2*a*#S*#T := by
    intro S hs T ht
    have hp : ∑ x ∈ S, ∑ y ∈ T, penalty G P a x y =
        if 2*a ≤ (G.edgeDensity S T : ℝ) ∧ G.IsUniform a S T then 0
        else (G.edgeDensity S T : ℝ) * #S * #T := by
      rw [← density_mul G S T (by exact_mod_cast (P.nonempty_of_mem_parts hs).card_pos)
        (by exact_mod_cast (P.nonempty_of_mem_parts ht).card_pos)]
      split_ifs with hd
      · exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => by
          simp only [penalty,P.part_eq_of_mem hs hx,P.part_eq_of_mem ht hy,hd,and_self,ite_true]
      exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
        simp only [penalty,P.part_eq_of_mem hs hx,P.part_eq_of_mem ht hy,hd,ite_false]
    rw [hp,irreg]
    by_cases hu : G.IsUniform a S T
    · simp only [hu,and_true,ite_true,zero_add]
      split_ifs with hd
      · positivity
      gcongr
      exact le_of_not_ge hd
    simp only [hu,and_false,ite_false]
    have hle : (G.edgeDensity S T : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one S T
    apply le_add_of_le_of_nonneg _ (by positivity)
    gcongr
    exact mul_le_of_le_one_left (by positivity) hle
  refine (sum_le_sum (fun S hs => sum_le_sum (h S hs))).trans ?_
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum,P.sum_card_parts,card_univ,ZMod.card]
  simp only [← sum_mul,← mul_sum,← Nat.cast_sum,P.sum_card_parts,card_univ,ZMod.card]
  linarith

lemma cleaned_edges {a b t : ℝ} (ha : 0 < a) (ht : 0 < t) {B d : ℕ}
    (hd : d ∣ m) (htail : ∑ p ∈ (Primes d).filter (fun p => B < p), weight p ^ 2 ≤ a*t)
    (hr : (∑ S ∈ P.parts, ∑ T ∈ P.parts, irreg G a S T) ≤ a * (m:ℝ)^2)
    (E : Finset (ZMod m)) (hE : (#E : ℝ) ≤ a * m)
    (hx : ∀ x ∉ E, b * m ≤ (#(P.part x) : ℝ) ∧ Adapted B (P.part x)) :
    ∃ D : Finset (ZMod m × ZMod m), (#D : ℝ) ≤ 6*a*(m:ℝ)^2 ∧
      ∀ x y, G.Adj x y → (x,y) ∉ D →
        (b * m ≤ (#(P.part x) : ℝ) ∧ Adapted B (P.part x)) ∧
        (b * m ≤ (#(P.part y) : ℝ) ∧ Adapted B (P.part y)) ∧
        load B d x y ≤ t ∧ 2*a ≤ (G.edgeDensity (P.part x) (P.part y) : ℝ) ∧
        G.IsUniform a (P.part x) (P.part y) := by
  let I (x : ZMod m) : ℝ := if x ∈ E then 1 else 0
  let C (x y : ZMod m) := penalty G P a x y + I x + I y + load B d x y / t
  have hpos (x : ZMod m) : 0 ≤ I x := by unfold I; split <;> norm_num
  have hpen (x y : ZMod m) : 0 ≤ penalty G P a x y := by
    unfold penalty edge
    split_ifs <;> norm_num
  have hdiv (x y : ZMod m) := div_nonneg (load_nonneg B d x y) ht.le
  refine ⟨univ.filter (fun p => 1 ≤ C p.1 p.2),?_,?_⟩
  · have hI : ∑ x, I x = (#E : ℝ) := by simp [I]
    have hc : ∑ x, ∑ y, C x y ≤ 6*a*(m:ℝ)^2 := by
      have h₁ := penalty_bound G P a ha hr
      have h₂ := (div_le_iff₀ ht).mpr (show ∑ x : ZMod m, ∑ y, load B d x y ≤
        a * (m:ℝ)^2 * t by linarith [sum_load hd _ htail])
      have h₃ := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg m)
      simp only [C,sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul,card_univ,ZMod.card,
        ← mul_sum,hI]
      linarith
    rw [← sum_product' univ univ C,univ_product_univ] at hc
    apply le_trans _ hc
    rw [← sum_boole]
    refine sum_le_sum fun p _ => ?_
    split_ifs with h
    · exact h
    exact add_nonneg (add_nonneg (add_nonneg (hpen ..) (hpos _)) (hpos _)) (hdiv ..)
  intro x y hg hxy
  have hlt : penalty G P a x y + I x + I y + load B d x y / t < 1 :=
    lt_of_not_ge fun h => hxy (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hy1 := hpos y
  have hx1 := hpos x
  have hp := hpen x y
  have hd' := hdiv x y
  refine ⟨hx x ?_,hx y ?_,?_,?_⟩
  · intro he
    rw [show I x = 1 by simp [I,he]] at hlt
    linarith
  · intro he
    rw [show I y = 1 by simp [I,he]] at hlt
    linarith
  · exact (div_le_one ht).mp (by linarith)
  · by_contra h
    rw [show penalty G P a x y = 1 by simp [penalty,h,edge,hg]] at hlt
    linarith

end CoprimeThirds.Removal
