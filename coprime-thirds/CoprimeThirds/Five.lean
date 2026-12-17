module

public import CoprimeThirds.FiveBlock0
public import CoprimeThirds.FiveBlock1
public import CoprimeThirds.FiveBlock2
public import CoprimeThirds.FiveBlock3
public import CoprimeThirds.FiveBlock4
public import CoprimeThirds.FiveBlock5
public import CoprimeThirds.FiveBlock6
public import CoprimeThirds.FiveBlock7

/-! Combine all 56 ordered triples of cuts at length five. -/

@[expose] public section
namespace CoprimeThirds.Rank
namespace Five

set_option maxHeartbeats 1000000 in
lemma ordered {a b c : ℕ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ 5) : Cert a b c := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · exact case000
      · exact case001
      · exact case002
      · exact case003
      · exact case004
      · exact case005
    · rcases (show c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact case011
      · exact case012
      · exact case013
      · exact case014
      · exact case015
    · rcases (show c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 by omega) with rfl | rfl | rfl | rfl
      · exact case022
      · exact case023
      · exact case024
      · exact case025
    · rcases (show c = 3 ∨ c = 4 ∨ c = 5 by omega) with rfl | rfl | rfl
      · exact case033
      · exact case034
      · exact case035
    · rcases (show c = 4 ∨ c = 5 by omega) with rfl | rfl
      · exact case044
      · exact case045
    · rcases (show c = 5 by omega) with rfl
      · exact case055
  · rcases (show b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 by omega) with rfl | rfl | rfl | rfl | rfl
    · rcases (show c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact case111
      · exact case112
      · exact case113
      · exact case114
      · exact case115
    · rcases (show c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 by omega) with rfl | rfl | rfl | rfl
      · exact case122
      · exact case123
      · exact case124
      · exact case125
    · rcases (show c = 3 ∨ c = 4 ∨ c = 5 by omega) with rfl | rfl | rfl
      · exact case133
      · exact case134
      · exact case135
    · rcases (show c = 4 ∨ c = 5 by omega) with rfl | rfl
      · exact case144
      · exact case145
    · rcases (show c = 5 by omega) with rfl
      · exact case155
  · rcases (show b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 by omega) with rfl | rfl | rfl | rfl
    · rcases (show c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 by omega) with rfl | rfl | rfl | rfl
      · exact case222
      · exact case223
      · exact case224
      · exact case225
    · rcases (show c = 3 ∨ c = 4 ∨ c = 5 by omega) with rfl | rfl | rfl
      · exact case233
      · exact case234
      · exact case235
    · rcases (show c = 4 ∨ c = 5 by omega) with rfl | rfl
      · exact case244
      · exact case245
    · rcases (show c = 5 by omega) with rfl
      · exact case255
  · rcases (show b = 3 ∨ b = 4 ∨ b = 5 by omega) with rfl | rfl | rfl
    · rcases (show c = 3 ∨ c = 4 ∨ c = 5 by omega) with rfl | rfl | rfl
      · exact case333
      · exact case334
      · exact case335
    · rcases (show c = 4 ∨ c = 5 by omega) with rfl | rfl
      · exact case344
      · exact case345
    · rcases (show c = 5 by omega) with rfl
      · exact case355
  · rcases (show b = 4 ∨ b = 5 by omega) with rfl | rfl
    · rcases (show c = 4 ∨ c = 5 by omega) with rfl | rfl
      · exact case444
      · exact case445
    · rcases (show c = 5 by omega) with rfl
      · exact case455
  · rcases (show b = 5 by omega) with rfl
    · rcases (show c = 5 by omega) with rfl
      · exact case555

lemma all_cuts {a b c : ℕ} (ha : a ≤ 5) (hb : b ≤ 5) (hc : c ≤ 5) : Cert a b c := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ordered hab hbc hc
    rcases le_total a c with hac | hca
    · exact swap₂ (ordered hac hcb hb)
    exact swap₂ (swap₁ (ordered hca hab hb))
  rcases le_total a c with hac | hca
  · exact swap₁ (ordered hba hac hc)
  rcases le_total b c with hbc | hcb
  · exact swap₁ (swap₂ (ordered hbc hca ha))
  exact swap₁ (swap₂ (swap₁ (ordered hcb hba ha)))

end Five

open Five

theorem sorted_five : Sorted 5 5 := by
  intro f g h uf ug uh hf hg hh ha
  have hc (x : Row) : splitAt x ≤ 5 := cut_le _
  have hj : Joint (splitAt f) (splitAt g) (splitAt h) (vacant f) (vacant g) (vacant h) := by
    intro i j k hijk
    rw [branch_cost hf,branch_cost hg,branch_cost hh]
    have := ha i j k hijk
    simp only [Function.comp_apply] at this
    linarith
  have hs := all_cuts (hc f) (hc g) (hc h) _ _ _ _ _ _
    (data uf hf) (data ug hg) (data uh hh) hj
  unfold value at hs
  refine ⟨by linarith,?_⟩
  norm_num

end CoprimeThirds.Rank
