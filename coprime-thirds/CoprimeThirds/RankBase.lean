module

public import Mathlib

/-! # Rank scores and the terminal modulus three
The last step uses just the constraints for the two mixed and two
doubling triples. These estimates hold for real parameters Q ≥ 2.
-/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank
open Finset

def L (Q x : ℝ) := min (Q*x-1) ((Q*x-1)/(Q-1))

def mean {α : Type} [Fintype α] (f : α → ℝ) := (∑ i, f i) / Fintype.card α

def Flat {α : Type} (f : α → ℝ) : Prop := ∀ i j, f i = f j

def UnitRow {α : Type} (f : α → ℝ) : Prop := ∀ i, f i ∈ Set.Icc (0:ℝ) 1

def Conclusion {α : Type} [Fintype α] (Q : ℝ) (f g h : α → ℝ) : Prop :=
  let s := L Q (mean f) + L Q (mean g) + L Q (mean h)
  s ≤ 1 ∧ (Q < Fintype.card α → s = 1 → Flat f ∧ Flat g ∧ Flat h)

def Admissible {p : ℕ} (f g h : Fin p → ℝ) : Prop :=
  ∀ i j k : Fin p, p ≤ i.val+j.val+k.val → f i + g j + h k ≤ 1

def Sorted (p : ℕ) (Q : ℝ) : Prop :=
  ∀ f g h : Fin p → ℝ, UnitRow f → UnitRow g → UnitRow h →
    Antitone f → Antitone g → Antitone h →
    Admissible (L Q ∘ f) (L Q ∘ g) (L Q ∘ h) → Conclusion Q f g h

variable {Q x : ℝ}

lemma strict (hQ : 2 ≤ Q) : StrictMono (L Q) := by
  intro x y h
  have h₁ : Q*x-1 < Q*y-1 := sub_lt_sub_right (mul_lt_mul_of_pos_left h (by linarith)) _
  have h₂ := div_lt_div_of_pos_right h₁ (by linarith : 0 < Q-1)
  exact lt_min ((min_le_left ..).trans_lt h₁) ((min_le_right ..).trans_lt h₂)

lemma high (hQ : 2 ≤ Q) (hx : 1 / Q ≤ x) : L Q x = (Q*x-1)/(Q-1) := by
  have h : 1 ≤ x * Q := (div_le_iff₀ (by linarith)).mp hx
  exact min_eq_right (div_le_self (by nlinarith) (by linarith))

lemma low (hQ : 2 ≤ Q) (hx : x ≤ 1 / Q) : L Q x = Q*x-1 := by
  have h : x * Q ≤ 1 := (le_div_iff₀ (by linarith)).mp hx
  apply min_eq_left
  rw [le_div_iff₀ (by linarith : 0 < Q-1)]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show Q*x-1 ≤ 0 by nlinarith)
    (show 0 ≤ Q-2 by linarith)]

lemma range_L (hQ : 2 ≤ Q) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    L Q x ∈ Set.Icc (-1:ℝ) 1 := by
  have hq : 0 < Q := by linarith
  have hz := (strict hQ).monotone hx.1
  have ho := (strict hQ).monotone hx.2
  rw [low hQ (by positivity)] at hz
  rw [high (x := 1) hQ (by rw [div_le_iff₀ hq]; linarith),mul_one,div_self (by linarith)] at ho
  exact ⟨by linarith,ho⟩

private lemma scalar {a b : ℝ} (hQ : 2 ≤ Q) (ha : 1/Q ≤ a) (hb : 1/Q ≤ b)
    (h : L Q a + 2 * L Q b ≤ 1) :
    a + 2*b ≤ 1 + 2/Q ∧ (a + 2*b = 1 + 2/Q → L Q a + 2 * L Q b = 1) := by
  have hp : 0 < Q := by linarith
  have hm : 0 < Q - 1 := by linarith
  rw [high hQ ha, high hQ hb] at h ⊢
  constructor
  · field_simp at h ⊢
    linarith
  · intro he
    field_simp at he ⊢
    linarith

private lemma three_ordered {a b c : ℝ} (hQ : 2 ≤ Q) (ha : a ≤ 1) (hb : b ≤ 1)
    (hle : c ≤ b) (h₁ : L Q a + 2 * L Q b ≤ 1) (h₂ : L Q c + 2 * L Q b ≤ 1) :
    a+b+c ≤ 1+2/Q ∧ (a+b+c = 1+2/Q →
      b = c ∧ 1/Q ≤ a ∧ 1/Q ≤ b ∧ L Q a + 2 * L Q b = 1) := by
  have hp : 0 < Q := by linarith
  have hhalf : 1/Q ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  have hdiv : 2/Q = 2*(1/Q) := by ring
  by_cases hb' : b < 1/Q
  · exact ⟨by linarith,fun he => False.elim (by linarith)⟩
  have hb'' := not_lt.mp hb'
  rcases le_or_gt (1/Q) a with ha'|ha'
  · obtain ⟨h,h'⟩ := scalar hQ ha' hb'' h₁
    exact ⟨by linarith,fun he => ⟨by linarith,ha',hb'',h' (by linarith)⟩⟩
  have hlt : a+b+c < 1+2/Q := by
    by_cases hc : c ≤ 1/Q
    · linarith
    have := (scalar hQ (not_le.mp hc).le hb'' h₂).1
    linarith
  exact ⟨hlt.le,fun he => False.elim (hlt.ne he)⟩

/-- Equality forces both mixed triples to be tight and the nonzero rows
to have equal mass. No ordering of the two rows is assumed. -/
theorem three {a b c : ℝ} (hQ : 2 ≤ Q) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (h₁ : L Q a + 2 * L Q b ≤ 1) (h₂ : L Q a + 2 * L Q c ≤ 1)
    (h₃ : L Q c + 2 * L Q b ≤ 1) (h₄ : L Q b + 2 * L Q c ≤ 1) :
    a+b+c ≤ 1+2/Q ∧ (a+b+c = 1+2/Q →
      b = c ∧ 1/Q ≤ a ∧ 1/Q ≤ b ∧ L Q a + 2 * L Q b = 1 ∧ L Q a + 2 * L Q c = 1) := by
  rcases le_total c b with h|h
  · obtain ⟨hl,he⟩ := three_ordered hQ ha hb h h₁ h₃
    refine ⟨hl,fun hx => ?_⟩
    obtain ⟨rfl,h₁',h₂',h₃'⟩ := he hx
    exact ⟨rfl,h₁',h₂',h₃',h₃'⟩
  · obtain ⟨hl,he⟩ := three_ordered hQ ha hc h h₂ h₄
    refine ⟨by linarith,fun hx => ?_⟩
    obtain ⟨rfl,h₁',h₂',h₃'⟩ := he (by linarith)
    exact ⟨rfl,h₁',h₂',h₃',h₃'⟩

end CoprimeThirds.Rank
