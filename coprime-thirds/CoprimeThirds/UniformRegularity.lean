module

public import CoprimeThirds.UniformEnergy

/-! # Regularity with simultaneous prime constraints -/

@[expose] public section
namespace CoprimeThirds.Removal
open Finset Finpartition SimpleGraph

variable {m : ℕ} [NeZero m]

def Regular (B : ℕ) (a b : ℝ) (G : SimpleGraph (ZMod m)) [DecidableRel G.Adj] : Prop :=
  ∃ P : Finpartition (univ : Finset (ZMod m)),
    (∑ S ∈ P.parts, ∑ T ∈ P.parts, irreg G a S T) ≤ a * (m:ℝ)^2 ∧
    ∃ E : Finset (ZMod m), (#E : ℝ) ≤ a * m ∧
      ∀ x ∉ E, b * m ≤ (#(P.part x) : ℝ) ∧ Adapted B (P.part x)

lemma Regular.mono {B : ℕ} {a b b' : ℝ} {G : SimpleGraph (ZMod m)} [DecidableRel G.Adj]
    (h : Regular B a b G) (hb : b' ≤ b) : Regular B a b' G := by
  obtain ⟨P,hP,E,hE,hx⟩ := h
  exact ⟨P,hP,E,hE,fun x h => ⟨(mul_le_mul_of_nonneg_right hb (by positivity)).trans
    (hx x h).1,(hx x h).2⟩⟩

lemma regularity (B : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ (m : ℕ) [NeZero m], ∀ (G : SimpleGraph (ZMod m)) [DecidableRel G.Adj],
      Regular B a b G := by
  have aux : ∀ i L : ℕ, ∃ b : ℝ, 0 < b ∧ ∀ (m : ℕ) [NeZero m],
      ∀ (G : SimpleGraph (ZMod m)) [DecidableRel G.Adj],
      ∀ (F : Finset (Finset (ZMod m))) (f : ZMod m → ZMod m → ℝ),
      #F ≤ L → (∀ Q, Respects Q F → Blocks Q f) →
      error G f < i * (a^5 / 4 * (m:ℝ)^2) → Regular B a b G := by
    intro i
    induction i with
    | zero =>
      intro L
      refine ⟨1,by norm_num,?_⟩
      intro m hm G inst F f hF hf he
      have hn : 0 ≤ error G f := sum_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _
      simp only [Nat.cast_zero, zero_mul] at he
      exact (he.not_ge hn).elim
    | succ i ih =>
      intro L
      obtain ⟨K,b,hb,h⟩ := refine_sets B L a ha
      obtain ⟨b',hb',ih'⟩ := ih (K + K*K + K*K)
      refine ⟨min b b',lt_min hb hb',?_⟩
      intro m hm G inst F f hF hf he
      obtain ⟨P,hP,hres,E,hE,hx⟩ := h m F hF
      by_cases hr : (∑ S ∈ P.parts, ∑ T ∈ P.parts, irreg G a S T) ≤ a * (m:ℝ)^2
      · exact Regular.mono (b:=b) ⟨P,hr,E,hE,hx⟩ (min_le_left ..)
      obtain ⟨F',g,hF',hg,hh⟩ := improve G a ha ha1 P f (hf P hres)
      refine Regular.mono (ih' m G F' g (hF'.trans (by gcongr)) hg ?_) (min_le_right ..)
      have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hr) (show 0 < a^4/4 by positivity)
      rw [Nat.cast_succ] at he
      linarith
  obtain ⟨i,hi⟩ := exists_nat_gt (4 / a^5)
  obtain ⟨b,hb,h⟩ := aux i 0
  refine ⟨b,hb,?_⟩
  intro m hm G inst
  refine h m G ∅ (fun _ _ => 0) (by simp) (by intros; intro x y u v _ _; rfl) ?_
  have hle : error G (fun _ _ => 0) ≤ ∑ _ : ZMod m, ∑ _ : ZMod m, (1:ℝ) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    simp only [loss,edge,sub_zero]
    split <;> norm_num
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hle
  have hm0 := NeZero.pos m
  have hgt := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hi)
    (by positivity : 0 < (m:ℝ)^2)
  linarith

end CoprimeThirds.Removal
