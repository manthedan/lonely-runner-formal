module

public import RankThree.Defs
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Prod

/-! Finiteness of the Davenport constant and the standard basis construction. -/

public section
namespace RankThree
open Finset

variable {G ι : Type} [AddCommGroup G]

/-- In the absence of a zero sum, adjoining a new first term translates the
old partial sums away from zero, leaving room for a new empty prefix. -/
theorem prefixes (a : ι → G) (s : Finset ι)
    (h : ∀ t ⊆ s, t.Nonempty → ∑ i ∈ t, a i ≠ 0) :
    ∃ S : Finset G, S.card = s.card + 1 ∧ ∀ g ∈ S, ∃ t ⊆ s, ∑ i ∈ t, a i = g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{0}, by simp, ?_⟩
    intro g hg
    exact ⟨∅, Subset.rfl, by simpa using (mem_singleton.mp hg).symm⟩
  | @insert x s hx ih =>
    obtain ⟨S, hS, hr⟩ := ih fun t ht => h t (ht.trans (subset_insert x s))
    have step : ∀ g ∈ S, ∃ t ⊆ insert x s, t.Nonempty ∧ ∑ i ∈ t, a i = a x + g := by
      intro g hg
      obtain ⟨t, ht, rfl⟩ := hr g hg
      exact ⟨insert x t, insert_subset_insert x ht, insert_nonempty _ _,
        sum_insert (fun hxt => hx (ht hxt))⟩
    have hz : 0 ∉ S.image (a x + ·) := by
      intro hz
      obtain ⟨g, hg, he⟩ := mem_image.mp hz
      obtain ⟨t, ht, hn, he'⟩ := step g hg
      exact h t ht hn (he'.trans he)
    refine ⟨insert 0 (S.image (a x + ·)), ?_, ?_⟩
    · rw [card_insert_of_notMem hz, card_image_of_injective _ (add_right_injective _),
        card_insert_of_notMem hx, hS]
    · intro g hg
      rcases mem_insert.mp hg with rfl | hg
      · exact ⟨∅, empty_subset _, sum_empty⟩
      · obtain ⟨g', hg', rfl⟩ := mem_image.mp hg
        obtain ⟨t, ht, _, he⟩ := step g' hg'
        exact ⟨t, ht, he⟩

theorem force_of_card [Fintype G] (a : ι → G) (s : Finset ι)
    (hs : Fintype.card G ≤ s.card) : ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, a i = 0 := by
  by_contra hn
  obtain ⟨S, hS, _⟩ := prefixes a s fun t ht he h0 => hn ⟨t, ht, he, h0⟩
  have := S.card_le_univ
  omega

theorem davenport_forces [Fintype G] (a : Fin (davenport G) → G) :
    HasNonemptyZeroSum a := by
  have h : {r : ℕ | ∀ a : Fin r → G, HasNonemptyZeroSum a}.Nonempty := by
    refine ⟨Fintype.card G, ?_⟩
    intro b
    obtain ⟨s, _, hs, h0⟩ := force_of_card b univ (by simp)
    exact ⟨s, hs, h0⟩
  exact Nat.sInf_mem h a

theorem davenport_le {r : ℕ} (h : ∀ a : Fin r → G, HasNonemptyZeroSum a) :
    davenport G ≤ r :=
  Nat.sInf_le (s := {n : ℕ | ∀ a : Fin n → G, HasNonemptyZeroSum a}) h

theorem davenport_le_card [Fintype G] : davenport G ≤ Fintype.card G := by
  apply davenport_le
  intro a
  obtain ⟨s, _, hs, h0⟩ := force_of_card a univ (by simp)
  exact ⟨s, hs, h0⟩

/-- An interval of fewer than m indices cannot supply a positive multiple
of m copies of the generator of the cyclic group of order m. -/
private theorem avoid_interval {r m k : ℕ} (hm : 0 < m) (s : Finset (Fin r))
    (h : ∑ i ∈ s, (if k ≤ i.val ∧ i.val < k + (m-1) then 1 else 0 : ZMod m) = 0)
    (i : Fin r) (hi : i ∈ s) : ¬ (k ≤ i.val ∧ i.val < k + (m-1)) := by
  intro hmem
  let t := s.filter (fun j => k ≤ j.val ∧ j.val < k + (m-1))
  have hcard : t.card ≤ (Ico k (k + (m-1))).card := by
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro j hj
    exact mem_Ico.mpr (mem_filter.mp hj).2
  rw [Nat.card_Ico] at hcard
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h
  have hle := Nat.le_of_dvd (show 0 < t.card from card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hmem⟩⟩) h
  omega

/-- Prefixes of the tuple of p−1, p−1 and e−1 copies of the coordinate vectors. -/
@[expose] def basisTuple (p e r : ℕ) (i : Fin r) : ZMod p × ZMod p × ZMod e :=
  ((if 0 ≤ i.val ∧ i.val < 0 + (p-1) then 1 else 0),
   (if p-1 ≤ i.val ∧ i.val < p-1 + (p-1) then 1 else 0),
   (if 2*(p-1) ≤ i.val ∧ i.val < 2*(p-1) + (e-1) then 1 else 0))

theorem basisTuple_free {p e r : ℕ} (hp : 0 < p) (he : 0 < e)
    (hr : r ≤ 2*(p-1) + (e-1)) : ¬ HasNonemptyZeroSum (basisTuple p e r) := by
  rintro ⟨s, ⟨i, hi⟩, h⟩
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.fst (congrArg Prod.snd h)
  have h₃ := congrArg Prod.snd (congrArg Prod.snd h)
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero] at h₁ h₂ h₃
  have ha := avoid_interval (k := 0) hp s h₁ i hi
  have hb := avoid_interval (k := p-1) hp s h₂ i hi
  have hc := avoid_interval (k := 2*(p-1)) he s h₃ i hi
  omega

theorem lower_bound (p q : ℕ) (hp : p.Prime) (hq : 1 ≤ q) :
    p * q + 2 * p - 2 ≤ davenport (ZMod p × ZMod p × ZMod (p * q)) := by
  have he := Nat.mul_pos hp.pos hq
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p*q) := ⟨he.ne'⟩
  by_contra! h
  exact basisTuple_free hp.pos he (by omega) (davenport_forces (basisTuple p (p*q) _))

end RankThree
