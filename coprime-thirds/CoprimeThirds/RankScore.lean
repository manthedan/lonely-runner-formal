module

public import CoprimeThirds.RankBase

/-! # The signed rank score

Keeping the scores of individual entries fixed, raising the parameter
can only raise the aggregate score. The increase is strict on rows
containing both signs. Consequently a bound at the endpoint alone
suffices for both averaging and its equality case.
-/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank
open Finset

variable {p : ℕ} {Q R x : ℝ}

def pos (f : Fin p → ℝ) := ∑ i, max (f i) 0

def neg (f : Fin p → ℝ) := ∑ i, max (-f i) 0

def score (Q : ℝ) (f : Fin p → ℝ) :=
  min ((Q-1)*pos f - neg f) (pos f - neg f/(Q-1))

def SignedRow (f : Fin p → ℝ) : Prop :=
  Antitone f ∧ ∀ i, f i ∈ Set.Icc (-1:ℝ) 1

/-- Endpoint estimate in the signed variables. -/
def Endpoint (p : ℕ) : Prop :=
  ∀ f g h : Fin p → ℝ, SignedRow f → SignedRow g → SignedRow h → Admissible f g h →
    score p f + score p g + score p h ≤ p

lemma pos_nonneg (f : Fin p → ℝ) : 0 ≤ pos f :=
  sum_nonneg fun _ _ => le_max_right ..

lemma neg_nonneg (f : Fin p → ℝ) : 0 ≤ neg f :=
  sum_nonneg fun _ _ => le_max_right ..

lemma sum_parts (f : Fin p → ℝ) : (∑ i, f i) = pos f - neg f := by
  rw [pos,neg,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total (f i) 0 with h|h
  · rw [max_eq_right h,max_eq_left (_root_.neg_nonneg.mpr h),zero_sub,neg_neg]
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

private lemma identity (hQ : 2 ≤ Q) (x : ℝ) :
    (Q-1)*max (L Q x) 0 - max (-L Q x) 0 = Q*x-1 := by
  have hp : 0 < Q := by linarith
  have hq : 0 < Q-1 := by linarith
  rcases le_total x (1/Q) with hx|hx
  · have h : Q*x-1 ≤ 0 := by nlinarith [(le_div_iff₀ hp).mp hx]
    rw [low hQ hx, max_eq_right h, max_eq_left (_root_.neg_nonneg.mpr h)]
    ring
  · have h : 0 ≤ (Q*x-1)/(Q-1) := div_nonneg
      (by nlinarith [(div_le_iff₀ hp).mp hx]) hq.le
    rw [high hQ hx,max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero,
      mul_div_cancel₀ _ hq.ne']

lemma score_mean (hp : 0 < p) (hQ : 2 ≤ Q) (f : Fin p → ℝ) :
    score Q (L Q ∘ f) = p * L Q (mean f) := by
  have hq : 0 < Q-1 := by linarith
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have he : (Q-1)*pos (L Q ∘ f) - neg (L Q ∘ f) = p * (Q * mean f - 1) := by
    rw [pos,neg,mul_sum,← sum_sub_distrib]
    simp only [Function.comp_apply,identity hQ,sum_sub_distrib,← mul_sum,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mean]
    field_simp
  unfold score
  rw [show pos (L Q ∘ f) - neg (L Q ∘ f)/(Q-1) =
      ((Q-1)*pos (L Q ∘ f) - neg (L Q ∘ f))/(Q-1) by field_simp,he]
  rw [L,mul_min_of_nonneg _ _ hp'.le,mul_div_assoc]

lemma score_mono (hQ : 2 ≤ Q) (hle : Q ≤ R) (f : Fin p → ℝ) :
    score Q f ≤ score R f := by
  exact min_le_min
    (sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith : Q-1 ≤ R-1)
      (pos_nonneg f)) _)
    (sub_le_sub_left (div_le_div_of_nonneg_left (neg_nonneg f) (by linarith)
      (by linarith)) _)

lemma score_rigid (hQ : 2 ≤ Q) (hlt : Q < R) (f : Fin p → ℝ)
    (h : score R f ≤ score Q f) : score Q f ≤ ∑ i, f i := by
  rw [sum_parts]
  rcases (pos_nonneg f).eq_or_lt with hp|hp
  · exact (min_le_left ..).trans (by rw [← hp,mul_zero])
  rcases (neg_nonneg f).eq_or_lt with hn|hn
  · exact (min_le_right ..).trans (by rw [← hn,zero_div])
  have h₁ := mul_lt_mul_of_pos_right (by linarith : Q-1 < R-1) hp
  have h₂ := div_lt_div_of_pos_left hn (by linarith : 0 < Q-1) (by linarith : Q-1 < R-1)
  exact False.elim (h.not_gt (lt_min
    ((min_le_left ..).trans_lt (sub_lt_sub_right h₁ _))
    ((min_le_right ..).trans_lt (sub_lt_sub_left h₂ _))))

end CoprimeThirds.Rank
