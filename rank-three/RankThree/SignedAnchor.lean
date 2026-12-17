module

public import RankThree.CommonCompletion
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Four disjoint reserves realize translates of the same dense set.
To compare two short sums meeting at most one reserve each, use the
other two reserves. Swapping representations controls the discrepancy
between the four choices of a label for the same difference. -/
@[expose] public section
namespace RankThree
open Finset

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] {p e : ℕ} {M : ℤ}

/-- A modular discrepancy bound on signed relations of support at most p. -/
def ShortRelations (p : ℕ) (S : Finset ι) (y : ι → G) (c : ι → ZMod e) (M : ℤ) : Prop :=
  ∀ I ⊆ S, ∀ J ⊆ S, Disjoint I J → I.card + J.card ≤ p →
    (∑ i ∈ I, y i) = ∑ i ∈ J, y i →
    ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = (∑ i ∈ I, c i) - ∑ i ∈ J, c i

variable {S : Finset ι} {y : ι → G} {c : ι → ZMod e}

theorem ShortRelations.cancel (h : ShortRelations p S y c M) {I J : Finset ι}
    (hi : I ⊆ S) (hj : J ⊆ S) (hc : (I ∪ J).card ≤ p)
    (he : (∑ i ∈ I, y i) = ∑ i ∈ J, y i) :
    ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = (∑ i ∈ I, c i) - ∑ i ∈ J, c i := by
  have hd : Disjoint (I \ J) (J \ I) := disjoint_sdiff.mono_left sdiff_subset
  have hc' : (I \ J).card + (J \ I).card ≤ p := by
    rw [← card_union_of_disjoint hd]
    exact (card_le_card (union_subset_union sdiff_subset sdiff_subset)).trans hc
  have eq {A : Type} [AddCommGroup A] (f : ι → A) :
      (∑ i ∈ I \ J, f i) - (∑ i ∈ J \ I, f i) = (∑ i ∈ I, f i) - ∑ i ∈ J, f i := by
    have h1 := sum_inter_add_sum_sdiff I J f
    have h2 := sum_inter_add_sum_sdiff J I f
    rw [inter_comm] at h2
    rw [← h1, ← h2, add_sub_add_left_eq_sub]
  rw [← eq c]
  apply h _ (sdiff_subset.trans hi) _ (sdiff_subset.trans hj) hd hc'
  exact sub_eq_zero.mp ((eq y).trans (sub_eq_zero.mpr he))

private theorem two_fresh (u v : Fin 4) :
    ∃ k l : Fin 4, k ≠ u ∧ k ≠ v ∧ l ≠ u ∧ l ≠ v ∧ k ≠ l := by
  revert u v
  decide

theorem signed_anchor (hp : 2 ≤ p) (hm : 0 ≤ M) (h : ShortRelations p S y c M)
    (R : Fin 4 → Finset ι) (E : Finset G) (t : Fin 4 → G)
    (hs : ∀ j, R j ⊆ S) (hn : ∀ j, 16*(R j).card ≤ p)
    (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (ha : ∀ j, ∀ a ∈ E, ∃ I ⊆ R j, ∑ i ∈ I, y i = a + t j) :
    ∃ B : G → ZMod e,
    ∀ I ⊆ S, 8*I.card ≤ p+6 → (∃ j, ∀ k, k ≠ j → Disjoint I (R k)) →
    ∀ J ⊆ S, 8*J.card ≤ p+6 → (∃ j, ∀ k, k ≠ j → Disjoint J (R k)) →
    ∀ a ∈ E, ∀ b ∈ E, ∀ d ∈ E, ∀ g ∈ E,
      a-b+(∑ i ∈ I, y i) = d-g+(∑ i ∈ J, y i) →
      ∃ z : ℤ, |z| ≤ 3*M ∧ (z : ZMod e) =
        (B a - B b + ∑ i ∈ I, c i) - (B d - B g + ∑ i ∈ J, c i) := by
  classical
  choose! U hu eu using ha
  let V := fun j a => ∑ i ∈ U j a, c i
  let Z := fun k l a b => U k a ∪ U l b
  have zs (k l) (a) (ha : a ∈ E) (b) (hb : b ∈ E) : Z k l a b ⊆ R k ∪ R l :=
    union_subset_union (hu k a ha) (hu l b hb)
  have zy (k l) (hkl : k ≠ l) (a) (ha : a ∈ E) (b) (hb : b ∈ E) :
      ∑ i ∈ Z k l a b, y i = (a + t k) + (b + t l) := by
    unfold Z
    rw [sum_union ((hd k l hkl).mono (hu k a ha) (hu l b hb)), eu k a ha, eu l b hb]
  have zc (k l) (hkl : k ≠ l) (a) (ha : a ∈ E) (b) (hb : b ∈ E) :
      ∑ i ∈ Z k l a b, c i = V k a + V l b :=
    sum_union ((hd k l hkl).mono (hu k a ha) (hu l b hb))
  have swap (k) (a) (ha : a ∈ E) (b) (hb : b ∈ E) :
      ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = V 0 a + V k b - (V 0 b + V k a) := by
    by_cases hk : 0 = k
    · subst k
      exact ⟨0, by simpa, by rw [add_comm (V 0 a), sub_self, Int.cast_zero]⟩
    have hz := union_subset (hs 0) (hs k)
    have h₁ := zs 0 k a ha b hb
    have h₂ := zs 0 k b hb a ha
    rw [← zc 0 k hk a ha b hb, ← zc 0 k hk b hb a ha]
    apply h.cancel (h₁.trans hz) (h₂.trans hz)
    · exact (card_le_card (union_subset h₁ h₂)).trans ((card_union_le _ _).trans
        (by have := hn 0; have := hn k; omega))
    rw [zy 0 k hk a ha b hb, zy 0 k hk b hb a ha]
    abel
  refine ⟨V 0, ?_⟩
  rintro I hi ci ⟨u,hu'⟩ J hj cj ⟨v,hv'⟩ a ha b hb d hd' g hg hsum
  obtain ⟨k,l,hku,hkv,hlu,hlv,hkl⟩ := two_fresh u v
  have h₁ := zs k l a ha g hg
  have h₂ := zs k l d hd' b hb
  have h₃ := union_subset (hs k) (hs l)
  have di := (disjoint_union_right.mpr ⟨hu' k hku, hu' l hlu⟩).mono_right h₁
  have dj := (disjoint_union_right.mpr ⟨hv' k hkv, hv' l hlv⟩).mono_right h₂
  have hc : (I ∪ Z k l a g ∪ (J ∪ Z k l d b)).card ≤ p := by
    have hsub : I ∪ Z k l a g ∪ (J ∪ Z k l d b) ⊆ (I ∪ J) ∪ (R k ∪ R l) :=
      union_subset (union_subset_union subset_union_left h₁) (union_subset_union subset_union_right h₂)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have := hn k
    have := hn l
    have := card_union_le I J
    have := card_union_le (R k) (R l)
    omega
  have he : ∑ i ∈ I ∪ Z k l a g, y i = ∑ i ∈ J ∪ Z k l d b, y i := by
    rw [sum_union di, sum_union dj, zy k l hkl a ha g hg, zy k l hkl d hd' b hb]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_eq_sub_iff_add_eq_add] at hsum
    calc
      _ = (a + (∑ i ∈ I, y i) + g) + (t k + t l) := by abel
      _ = _ := by rw [hsum]; abel
  obtain ⟨x,hx,ex⟩ := h.cancel (union_subset hi (h₁.trans h₃)) (union_subset hj (h₂.trans h₃)) hc he
  obtain ⟨w,hw,ew⟩ := swap k a ha d hd'
  obtain ⟨z,hz,ez⟩ := swap l g hg b hb
  refine ⟨x+w+z, (abs_add_le _ _).trans (by have := abs_add_le x w; omega), ?_⟩
  rw [Int.cast_add, Int.cast_add, ex, ew, ez, sum_union di, sum_union dj,
    zc k l hkl a ha g hg, zc k l hkl d hd' b hb]
  abel

end RankThree
