module

public import CoprimeThirds.RankPacking

/-! # Length five

A cut selects one of the two affine branches on each entry. The
inequalities below follow the integer certificates of the odd-degree
paper. The variables are vacant proportions and normalized costs. -/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank.Five
open Finset

abbrev Row := Fin 5 → ℝ

def cost (u : ℕ) (x : Row) (i : Fin 5) : ℝ :=
  if i.val < u then 5*x i else 20*x i - 12

structure Data (u : ℕ) (x : Row) (z : ℝ) : Prop where
  mono : Monotone x
  lo : 0 ≤ x 0
  hi : x 4 ≤ 1
  before : ∀ i : Fin 5, i.val < u → 5*x i ≤ 4
  after : ∀ i : Fin 5, u ≤ i.val → 4 ≤ 5*x i
  first : 5*(x 0 + x 1 + x 2 + x 3 + x 4) ≤ 40*z
  second : 5*(x 0 + x 1 + x 2 + x 3 + x 4) ≤ 10*z + 15

def Joint (a b c : ℕ) (x y z : Row) : Prop :=
  ∀ i j k : Fin 5, 5 ≤ i.val+j.val+k.val →
    8 ≤ cost a x i + cost b y j + cost c z k

def Cert (a b c : ℕ) : Prop :=
  ∀ (x y z : Row) (r s t : ℝ), Data a x r → Data b y s → Data c z t →
    Joint a b c x y z → 1 ≤ r+s+t

def vacant (f : Row) : Row := fun i => 1 - f i
def value (f : Row) := (1 - L 5 (mean f))/2
def splitAt (f : Row) := cut (L 5 ∘ f)

lemma branches {f : Row} (ha : Antitone f) (i : Fin 5) :
    i.val < splitAt f ↔ 1/5 < f i := by
  have hm := strict (by norm_num : (2 : ℝ) ≤ 5)
  rw [splitAt,← positive_iff (hm.monotone.comp_antitone ha), positive,mem_filter]
  simp only [mem_univ,true_and,Function.comp_apply]
  rw [← hm.lt_iff_lt (a := 1/5) (b := f i)]
  norm_num [L]

lemma data {f : Row} (hu : UnitRow f) (ha : Antitone f) :
    Data (splitAt f) (vacant f) (value f) := by
  have h := min_le_left (5*mean f-1) ((5*mean f-1)/(5-1))
  have k := min_le_right (5*mean f-1) ((5*mean f-1)/(5-1))
  simp only [mean,Fintype.card_fin,Fin.sum_univ_five,Nat.cast_ofNat] at h k
  constructor
  · exact fun _ _ h => sub_le_sub_left (ha h) _
  · exact sub_nonneg.mpr (hu _).2
  · exact sub_le_self _ (hu _).1
  · intro i hi; unfold vacant; linarith [(branches ha i).mp hi]
  · intro i hi
    have := not_lt.mp (mt (branches ha i).mpr (not_lt.mpr hi))
    unfold vacant; linarith
  all_goals
    simp only [value,vacant,L,mean,Fintype.card_fin,Fin.sum_univ_five,Nat.cast_ofNat]
    linarith only [h,k]

lemma branch_cost {f : Row} (ha : Antitone f) (i : Fin 5) :
    cost (splitAt f) (vacant f) i = 4 * (1 - L 5 (f i)) := by
  unfold cost vacant
  split
  next h => rw [high (by norm_num) ((branches ha i).mp h).le]; ring
  next h => rw [low (by norm_num) (not_lt.mp (mt (branches ha i).mpr h))]; ring

lemma swap₁ {a b c : ℕ} (h : Cert a b c) : Cert b a c := by
  intro x y z r s t hx hy hz hh
  rw [add_comm r s]
  apply h _ _ _ _ _ _ hy hx hz
  intro i j k hijk
  rw [add_comm (cost a y i)]
  exact hh j i k (by omega)

lemma swap₂ {a b c : ℕ} (h : Cert a b c) : Cert a c b := by
  intro x y z r s t hx hy hz hh
  rw [add_right_comm]
  apply h _ _ _ _ _ _ hx hz hy
  intro i j k hijk
  rw [add_right_comm]
  exact hh i k j (by omega)

end CoprimeThirds.Rank.Five
