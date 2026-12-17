module

public import RankThree.CommonCompletion
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Two disjoint reserves give a coherent modular label on a dense set
of the plane. The second reserve realizes translates of the first. -/

public section
namespace RankThree.Balanced
open Finset
variable {G ι : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq ι]
  {p e : ℕ} [Fact p.Prime] [Module (ZMod p) G] {S : Finset ι} {y : ι → G} {M : ℤ}

omit [DecidableEq G] in
/-- Equal sums on sets using at most p positions can be completed to zero
by the very same subset. Their modular discrepancies are therefore small. -/
theorem discrepancy (h : Balanced p S y) (c : ι → ZMod e) (f : Finset ι → ℤ)
    (hf : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → |f I| ≤ M ∧ (f I : ZMod e) = ∑ i ∈ I, c i)
    {I J : Finset ι} (hi : I ⊆ S) (hj : J ⊆ S) (hc : (I ∪ J).card ≤ p)
    (he : ∑ i ∈ I, y i = ∑ i ∈ J, y i) :
    ∃ z : ℤ, |z| ≤ 2*M ∧ (z : ZMod e) = (∑ i ∈ I, c i) - ∑ i ∈ J, c i := by
  obtain ⟨A,ha,ea⟩ := h.complete _ hc (-(∑ i ∈ I, y i))
  obtain ⟨hs,hd⟩ := subset_sdiff.mp ha
  obtain ⟨di,dj⟩ := disjoint_union_left.mp hd.symm
  obtain ⟨h₁,e₁⟩ := hf _ (union_subset hi hs) (by rw [sum_union di, ea, add_neg_cancel])
  obtain ⟨h₂,e₂⟩ := hf _ (union_subset hj hs) (by rw [sum_union dj, ea, he, add_neg_cancel])
  refine ⟨f (I ∪ A) - f (J ∪ A), (abs_sub _ _).trans (by omega), ?_⟩
  rw [Int.cast_sub, e₁, e₂, sum_union di, sum_union dj, add_sub_add_right_eq_sub]

/-- On the dense anchor set, differences of labels are well defined up to
a bounded error, also after adding short sums from outside the reserves. -/
theorem anchor (h : Balanced p S y) (c : ι → ZMod e) (f : Finset ι → ℤ)
    (hf : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → |f I| ≤ M ∧ (f I : ZMod e) = ∑ i ∈ I, c i) :
    ∃ R ⊆ S, R.card ≤ p ∧ ∃ E : Finset G, ∃ B : G → ZMod e,
      Fintype.card G ≤ 10^30*E.card ∧
      ∀ I ⊆ S \ R, 8*I.card ≤ p+6 → ∀ J ⊆ S \ R, 8*J.card ≤ p+6 →
      ∀ a ∈ E, ∀ b ∈ E, ∀ d ∈ E, ∀ g ∈ E,
      a-b+(∑ i ∈ I, y i) = d-g+(∑ i ∈ J, y i) →
      ∃ z : ℤ, |z| ≤ 4*M ∧ (z : ZMod e) =
        (B a - B b + ∑ i ∈ I, c i) - (B d - B g + ∑ i ∈ J, c i) := by
  classical
  obtain ⟨X,Y,E,t,hX,hY,hd,hc,he,hx,hy⟩ :=
    dense_pair h.dim S y (fun V hv => (h.line V hv).2)
  choose! A hA ea using hx
  choose! D hD ed using hy
  let R := X ∪ Y
  have hr : R ⊆ S := union_subset hX hY
  have hrc : 8*R.card ≤ p := by rwa [show R.card = X.card + Y.card from card_union_of_disjoint hd]
  let Z (a b) := A a ∪ D b
  have hz (a) (ha : a ∈ E) (b) (hb : b ∈ E) : Z a b ⊆ R :=
    union_subset_union (hA a ha) (hD b hb)
  have hyz (a) (ha : a ∈ E) (b) (hb : b ∈ E) : ∑ i ∈ Z a b, y i = a + (b + t) := by
    unfold Z
    rw [sum_union (hd.mono (hA a ha) (hD b hb)), ea a ha, ed b hb]
  have hcz (a) (ha : a ∈ E) (b) (hb : b ∈ E) :
      ∑ i ∈ Z a b, c i = (∑ i ∈ A a, c i) + ∑ i ∈ D b, c i :=
    sum_union (hd.mono (hA a ha) (hD b hb))
  refine ⟨R,hr,by omega,E,fun a => ∑ i ∈ A a, c i,he,?_⟩
  intro I hi ci J hj cj a ha b hb d hd' g hg hsum
  obtain ⟨hiS,hiR⟩ := subset_sdiff.mp hi
  obtain ⟨hjS,hjR⟩ := subset_sdiff.mp hj
  have di := hiR.symm.mono_left (hz a ha g hg)
  have dj := hjR.symm.mono_left (hz d hd' b hb)
  have hcard : (Z a g ∪ I ∪ (Z d b ∪ J)).card ≤ p := by
    have hsub : Z a g ∪ I ∪ (Z d b ∪ J) ⊆ R ∪ (I ∪ J) := union_subset
      (union_subset_union (hz a ha g hg) subset_union_left)
      (union_subset_union (hz d hd' b hb) subset_union_right)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have := card_union_le I J
    have := (Fact.out : p.Prime).two_le
    omega
  have hsum' : ∑ i ∈ Z a g ∪ I, y i = ∑ i ∈ Z d b ∪ J, y i := by
    rw [sum_union di, sum_union dj, hyz a ha g hg, hyz d hd' b hb]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_eq_sub_iff_add_eq_add] at hsum
    calc
      _ = (a + (∑ i ∈ I, y i) + g) + t := by abel
      _ = _ := by rw [hsum]; abel
  obtain ⟨u,hu,eu⟩ := h.discrepancy c f hf (union_subset ((hz a ha g hg).trans hr) hiS)
    (union_subset ((hz d hd' b hb).trans hr) hjS) hcard hsum'
  obtain ⟨v,hv,ev⟩ := h.discrepancy c f hf ((hz b hb g hg).trans hr)
    ((hz g hg b hb).trans hr)
    ((card_le_card (union_subset (hz b hb g hg) (hz g hg b hb))).trans (by omega))
    (by rw [hyz b hb g hg, hyz g hg b hb]; abel)
  refine ⟨u-v, (abs_sub _ _).trans (by omega), ?_⟩
  rw [Int.cast_sub, eu, ev, sum_union di, sum_union dj, hcz a ha g hg, hcz d hd' b hb,
    hcz b hb g hg, hcz g hg b hb]
  ring

end RankThree.Balanced
