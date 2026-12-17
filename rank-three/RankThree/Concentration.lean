module

public import RankThree.Lower
public import Mathlib.Data.Finset.Powerset

/-! Concentration for long zero-sum-free sequences. Each pair of unequal
entries gives three new sums on adjoining the pair to the remaining tuple. -/

public section
namespace RankThree
open Finset

variable {ι G : Type} [AddCommGroup G] [DecidableEq G]

private def sums (a : ι → G) (S : Finset ι) :=
  S.powerset.image (fun t => ∑ i ∈ t, a i)

private theorem count_pair [DecidableEq ι] (a : ι → G) {x y : ι} (S : Finset ι)
    (hx : x ∉ S) (hy : y ∉ S) (hne : a x ≠ a y)
    (h : ∀ t ⊆ insert x (insert y S), t.Nonempty → ∑ i ∈ t, a i ≠ 0) :
    (sums a S).card + 3 ≤ (sums a (insert x (insert y S))).card := by
  have hxy : x ≠ y := fun e => hne (congrArg a e)
  have hx0 : a x ≠ 0 := by
    simpa using h {x} (by simp) (singleton_nonempty _)
  have hy0 : a y ≠ 0 := by
    simpa using h {y} (by simp) (singleton_nonempty _)
  let T := (sums a S).image (fun g => a x + a y + g)
  have hm : ∀ g ∈ T, g ∈ sums a (insert x (insert y S)) ∧ g ≠ 0 ∧ g ≠ a x ∧ g ≠ a y := by
    intro g hg
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hg
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    have hs := mem_powerset.mp ht
    have hxt : x ∉ t := fun e => hx (hs e)
    have hyt : y ∉ t := fun e => hy (hs e)
    have hxt' : x ∉ insert y t := by simp [hxy, hxt]
    have he : ∑ i ∈ insert x (insert y t), a i = a x + a y + ∑ i ∈ t, a i := by
      rw [sum_insert hxt', sum_insert hyt, add_assoc]
    have hs' := insert_subset_insert x (insert_subset_insert y hs)
    refine ⟨mem_image.mpr ⟨_, mem_powerset.mpr hs', he⟩, ?_, ?_, ?_⟩
    · rw [← he]
      exact h _ hs' (insert_nonempty _ _)
    · have := h (insert y t) ((insert_subset_insert y hs).trans (subset_insert x _))
        (insert_nonempty _ _)
      rw [sum_insert hyt] at this
      rw [add_assoc]
      simpa using this
    · have := h (insert x t) (insert_subset_insert x (hs.trans (subset_insert y S)))
        (insert_nonempty _ _)
      rw [sum_insert hxt] at this
      rw [add_comm (a x), add_assoc]
      simpa using this
  have hn : a y ∉ T := fun h => (hm _ h).2.2.2 rfl
  have hn' : a x ∉ insert (a y) T := by
    simpa [hne] using (show a x ∉ T from fun h => (hm _ h).2.2.1 rfl)
  have hn0 : 0 ∉ insert (a x) (insert (a y) T) := by
    simpa [Ne.symm hx0, Ne.symm hy0] using (show 0 ∉ T from fun h => (hm _ h).2.1 rfl)
  have hs : insert 0 (insert (a x) (insert (a y) T)) ⊆ sums a (insert x (insert y S)) := by
    intro g hg
    simp only [mem_insert] at hg
    rcases hg with rfl | rfl | rfl | hg
    · exact mem_image.mpr ⟨∅, by simp, sum_empty⟩
    · exact mem_image.mpr ⟨{x}, by simp, sum_singleton _ _⟩
    · exact mem_image.mpr ⟨{y}, by simp, sum_singleton _ _⟩
    · exact (hm _ hg).1
  have hc := card_le_card hs
  have ht : T.card = (sums a S).card := card_image_of_injective _ (add_right_injective _)
  rw [card_insert_of_notMem hn0, card_insert_of_notMem hn', card_insert_of_notMem hn, ht] at hc
  exact hc

private theorem concentration_count (a : ι → G) (S : Finset ι)
    (h : ∀ t ⊆ S, t.Nonempty → ∑ i ∈ t, a i ≠ 0) :
    ∃ g : G, 3 * S.card + 2 ≤ 2 * (sums a S).card + (S.filter (a · = g)).card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hp : ∃ x ∈ S, ∃ y ∈ S, a x ≠ a y
    · obtain ⟨x, hx, y, hy, hne⟩ := hp
      have hy' : y ∈ S.erase x := mem_erase.mpr ⟨fun he => hne (congrArg a he.symm), hy⟩
      let R := (S.erase x).erase y
      have hs : R ⊂ S := (erase_ssubset hy').trans (erase_ssubset hx)
      have heq : insert x (insert y R) = S := by
        rw [show insert y R = S.erase x from insert_erase hy', insert_erase hx]
      obtain ⟨g, hg⟩ := ih R hs fun t ht => h t (ht.trans hs.1)
      have hR : x ∉ R := fun he => notMem_erase _ _ (erase_subset y _ he)
      have hR' : y ∉ R := notMem_erase _ _
      have hc := count_pair a R hR hR' hne (heq.symm ▸ h)
      rw [heq] at hc
      have hf := card_le_card (filter_subset_filter (fun i => a i = g) hs.1)
      have hl : S.card = R.card + 2 := by
        rw [← heq, card_insert_of_notMem (by
          simp [hR, show x ≠ y from fun he => hne (congrArg a he)]),
          card_insert_of_notMem hR']
      exact ⟨g, by omega⟩
    · obtain ⟨P, hP, hsub⟩ := prefixes a S h
      have hs : P ⊆ sums a S := by
        intro z hz
        obtain ⟨t, ht, he⟩ := hsub z hz
        exact mem_image.mpr ⟨_, mem_powerset.mpr ht, he⟩
      have hc := card_le_card hs
      obtain ⟨g, hg⟩ : ∃ g, ∀ i ∈ S, a i = g := by
        rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
        · exact ⟨0, by simp⟩
        · exact ⟨a i, fun j hj => by_contra fun he => hp ⟨j, hj, i, hi, he⟩⟩
      refine ⟨g, ?_⟩
      rw [filter_true_of_mem hg]
      omega

end RankThree

namespace RankThree
open Finset
variable {ι : Type} {q m : ℕ}

/-- A value occurring more than q/2 times in a zero-sum-free sequence
generates the additive cyclic group, i.e. it is a multiplicative unit. -/
theorem unit_of_majority (hq : 0 < q) (a : ι → ZMod q) (S : Finset ι)
    (h : ∀ t ⊆ S, t.Nonempty → ∑ i ∈ t, a i ≠ 0)
    (g : ZMod q) (hg : q < 2 * (S.filter (a · = g)).card) : IsUnit g := by
  have : NeZero q := ⟨hq.ne'⟩
  have hord : (S.filter (a · = g)).card < addOrderOf g := by
    by_contra! hle
    obtain ⟨t, ht, ht'⟩ := exists_subset_card_eq hle
    apply h t (ht.trans (filter_subset _ _)) (card_pos.mp (by
      rw [ht']
      exact addOrderOf_pos g))
    rw [sum_congr rfl (show ∀ i ∈ t, a i = g from fun i hi => (mem_filter.mp (ht hi)).2),
      sum_const, ht', addOrderOf_nsmul_eq_zero]
  rw [← ZMod.natCast_zmod_val g, ZMod.addOrderOf_coe _ hq.ne'] at hord
  rw [ZMod.natCast_zmod_val] at hord
  rw [← ZMod.natCast_zmod_val g, ZMod.isUnit_iff_coprime, Nat.Coprime, Nat.gcd_comm]
  by_contra hn
  have hd : 2 ≤ q.gcd g.val := by
    have := Nat.gcd_pos_of_pos_left g.val hq
    omega
  have hdiv := Nat.div_le_div_left (a := q) hd (by decide)
  omega

/-- Concentration in the cyclic kernel. The strict estimate suffices already
for q ≥ 6m. -/
theorem concentration (hq : 0 < q) (hm : 6*m ≤ q) (a : ι → ZMod q) (S : Finset ι)
    (h : ∀ t ⊆ S, t.Nonempty → ∑ i ∈ t, a i ≠ 0)
    (hlen : q ≤ S.card + m) :
    ∃ g : ZMod q, IsUnit g ∧ S.card < (S.filter (a · = g)).card + 2*m := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨g, hg⟩ := concentration_count a S h
  have hc := (sums a S).card_le_univ
  rw [ZMod.card] at hc
  exact ⟨g, unit_of_majority hq a S h g (by omega), by omega⟩

end RankThree
