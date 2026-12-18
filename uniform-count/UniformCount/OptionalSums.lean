module

public import UniformCount.DigitGrowth
public import UniformCount.Density
import Mathlib.Tactic.Ring

/-! The two growth regimes in Projection §4. A predicate on families of
exchange indices records availability, in particular disjointness of
endpoints. The budget k counts exchanges, not endpoints. -/

@[expose] public section
namespace UniformCount
open Finset
variable {G I : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq I]
  {N d k C D M : ℕ}

def optional (a : I → G) (T : Finset I) := T.powerset.image (fun t => ∑ i ∈ t, a i)

omit [DecidableEq I] in
theorem optional_nonempty (a : I → G) (T : Finset I) : (optional a T).Nonempty :=
  T.powerset_nonempty.image _

theorem optional_grow (a : I → G) (T : Finset I) (i : I) (hi : i ∉ T) :
    (optional a T).card + ((optional a T).filter fun y => y+a i ∉ optional a T).card ≤
      (optional a (insert i T)).card := by
  let Y := optional a T
  let B := Y.filter fun y => y+a i ∉ Y
  have hd : Disjoint Y (B.image (· + a i)) := by
    refine disjoint_right.mpr ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  change Y.card + B.card ≤ _
  rw [← card_image_of_injective B (add_left_injective _), ← card_union_of_disjoint hd]
  apply card_le_card
  apply union_subset
  · exact image_mono _ (powerset_mono.mpr (subset_insert ..))
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  have ht' := mem_powerset.mp ht
  exact mem_image.mpr ⟨insert i t, mem_powerset.mpr (insert_subset_insert i ht'),
    by rw [sum_insert (fun h => hi (ht' h)), add_comm]⟩

variable [Fintype G]

private theorem optional_initial (hn : ∀ x : G, N • x = 0)
    (hd : d ≤ 3) (hD : 1 ≤ D) (hk : k/200+2 ≤ N)
    (a : I → G) (P : Finset I → Prop) (U : Finset I → Finset I)
    (h₀ : P ∅) (hu : ∀ T, P T → T.card ≤ 2*k → ∀ i ∈ U T, i ∉ T ∧ P (insert i T))
    (hg : ∀ T, P T → T.card ≤ 2*k →
      N^d ≤ D * Nat.card (AddSubgroup.closure (↑((U T).image a) : Set G))) :
    ∃ T, P T ∧ T.card ≤ k ∧ (k+200)^d ≤ 200^d*(2*D)*(optional a T).card := by
  suffices aux : ∀ m ≤ k, ∃ T, P T ∧ T.card ≤ m ∧
      (m+200)^d ≤ 200^d*(2*D)*(optional a T).card from aux k le_rfl
  intro m hm
  induction m with
  | zero =>
    refine ⟨∅,h₀,by simp,?_⟩
    rw [zero_add, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (card_pos.mpr (optional_nonempty ..)))
  | succ m ih =>
    obtain ⟨T,hT,ht,hsize⟩ := ih (by omega)
    let Y := optional a T
    by_cases hb : (m+1+200)^d ≤ 200^d*(2*D)*Y.card
    · exact ⟨T,hT,by omega,hb⟩
    let s := m/200+2
    have hsmall : 2*D*Y.card < s^d := by
      by_contra! hle
      apply hb
      calc
        _ ≤ (200*s)^d := Nat.pow_le_pow_left (by unfold s; omega) _
        _ = 200^d*s^d := mul_pow ..
        _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hle
    obtain ⟨x,hx,hgain⟩ := digit_growth hn (by unfold s; omega : 1 ≤ s)
      (by unfold s; omega) hd hD Y _ (optional_nonempty ..) (hg T hT (by omega)) hsmall
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hit,hp⟩ := hu T hT (by omega) i hi
    refine ⟨insert i T,hp,by rw [card_insert_of_notMem hit]; omega,?_⟩
    rw [show m.succ + 200 = m + 200 + 1 by omega]
    apply le_trans _ (Nat.mul_le_mul_left _ (optional_grow a T i hit))
    apply growth_budget _ (by omega) hd hsize
    apply (Nat.mul_le_mul_left 7 hgain.le).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold s; omega)

theorem optional_half (hn : ∀ x : G, N • x = 0)
    (hd : d ≤ 3) (hD : 1 ≤ D) (hk : k/200+2 ≤ N)
    (hC : Fintype.card G * (200^d * (2*D)) ≤ C * (k+200)^d) (hM : C*M < k)
    (a : I → G) (P : Finset I → Prop) (U : Finset I → Finset I)
    (h₀ : P ∅) (hu : ∀ T, P T → T.card ≤ 2*k → ∀ i ∈ U T, i ∉ T ∧ P (insert i T))
    (hg : ∀ T, P T → T.card ≤ 2*k →
      N^d ≤ D * Nat.card (AddSubgroup.closure (↑((U T).image a) : Set G)))
    (step : ∀ T, P T → T.card ≤ 2*k → ∀ Y : Finset G, Y.Nonempty →
      2*Y.card ≤ Fintype.card G →
      ∃ i ∈ U T, Y.card ≤ M*(Y.filter fun y => y+a i ∉ Y).card) :
    ∃ T, P T ∧ T.card ≤ 2*k ∧ Fintype.card G < 2*(optional a T).card := by
  let L := Fintype.card G
  by_contra! hfail
  have aux (j : ℕ) (hj : j ≤ k) :
      ∃ T, P T ∧ T.card ≤ k+j ∧ L ≤ C*(optional a T).card ∧
        j*L ≤ C*M*(optional a T).card := by
    induction j with
    | zero =>
      obtain ⟨T,hT,ht,hsize⟩ := optional_initial hn hd hD hk a P U h₀ hu hg
      refine ⟨T,hT,ht,?_,by simp⟩
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 200^d*(2*D) from
        Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
      exact hC.trans ((Nat.mul_le_mul_left C hsize).trans (by exact le_of_eq (by ring)))
    | succ j ih =>
      obtain ⟨T,hT,ht,hsize,hj'⟩ := ih (by omega)
      obtain ⟨i,hi,hgain⟩ := step T hT (by omega) _ (optional_nonempty ..) (hfail T hT (by omega))
      obtain ⟨hit,hp⟩ := hu T hT (by omega) i hi
      have hsum := optional_grow a T i hit
      refine ⟨insert i T,hp,by rw [card_insert_of_notMem hit]; omega,
        hsize.trans (Nat.mul_le_mul_left _ (by omega)),?_⟩
      rw [Nat.succ_mul]
      have hnew := hsize.trans (Nat.mul_le_mul_left C hgain)
      rw [← mul_assoc] at hnew
      exact (Nat.add_le_add hj' hnew).trans (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hsum)
  obtain ⟨T,_,_,_,hx⟩ := aux k le_rfl
  exact (Nat.mul_lt_mul_of_pos_right hM (show 0 < L from Fintype.card_pos)).not_ge
    (hx.trans (Nat.mul_le_mul_left _ (card_le_univ _)))

end UniformCount
