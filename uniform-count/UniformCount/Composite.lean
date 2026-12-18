module

public import UniformCount.AlonDubiner
public import UniformCount.Standard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Short zeros at arbitrary moduli. A zero modulo a divisor gives one
block whose sum can be divided by that divisor. Repeating the procedure
on the divided sums preserves the precise number of positions selected. -/

public section
namespace UniformCount
open Finset

variable {ι : Type} [DecidableEq ι] {p d : ℕ}

/-- Extract one more block for every additional p positions. -/
theorem extract_blocks {l : ℕ} (hp : 0 < p) (a : ι → ZMod p × ZMod p × ZMod p)
    (h : ∀ S : Finset ι, l ≤ S.card → ∃ t ⊆ S, t.card = p ∧ ∑ i ∈ t, a i = 0)
    (S : Finset ι) (k : ℕ) (hs : l + p * k ≤ S.card) :
    ∃ B : Finset (Finset ι), B.card = k + 1 ∧ (↑B : Set (Finset ι)).PairwiseDisjoint id ∧
      ∀ t ∈ B, t ⊆ S ∧ t.card = p ∧ ∑ i ∈ t, a i = 0 := by
  induction k generalizing S with
  | zero =>
    obtain ⟨t, ht, hc, hz⟩ := h S (by simpa using hs)
    exact ⟨{t}, by simp, by simp, by simpa using And.intro ht (And.intro hc hz)⟩
  | succ k ih =>
    obtain ⟨t, ht, hc, hz⟩ := h S (by omega)
    obtain ⟨B, hb, hd, ha⟩ := ih (S \ t) (by
      have := card_sdiff_add_card_eq_card ht
      rw [Nat.mul_succ] at hs
      omega)
    have dis (u : Finset ι) (hu : u ∈ B) : Disjoint t u :=
      disjoint_sdiff.mono_right (ha u hu).1
    have hnot : t ∉ B := by
      intro hu
      have he : t = ∅ := disjoint_self.mp (dis t hu)
      rw [he, card_empty] at hc
      exact hp.ne hc
    refine ⟨insert t B, by rw [card_insert_of_notMem hnot, hb], ?_, ?_⟩
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hd, fun u hu _ => dis u hu⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨ht, hc, hz⟩
      exact ⟨(ha u hu).1.trans sdiff_subset, (ha u hu).2⟩

/-- Multiply all three coordinates by the common divisor p. -/
@[expose] def cubeInclusion (p d : ℕ) :
    ZMod d × ZMod d × ZMod d →+ ZMod (p*d) × ZMod (p*d) × ZMod (p*d) where
  toFun x := ((inclusion p d x.1).2.2, (inclusion p d x.2.1).2.2, (inclusion p d x.2.2).2.2)
  map_zero' := by simp
  map_add' := by intros; simp

theorem cubeInclusion_injective (p d : ℕ) (hp : 0 < p) (hd : 0 < d) :
    Function.Injective (cubeInclusion p d) := by
  let : NeZero d := ⟨hd.ne'⟩
  intro x y h
  have inj (u v : ZMod d) (he : (inclusion p d u).2.2 = (inclusion p d v).2.2) : u = v := by
    apply inclusion_injective p d hp hd
    rw [inclusion_val, inclusion_val] at he ⊢
    exact Prod.ext rfl (Prod.ext rfl he)
  simp only [Prod.ext_iff] at h ⊢
  exact ⟨inj _ _ h.1, inj _ _ h.2.1, inj _ _ h.2.2⟩

omit [DecidableEq ι] in
theorem lift_block [NeZero (p*d)] (t : Finset ι) (a : ι → ZMod (p*d))
    (hz : ∑ i ∈ t, ((a i).val : ZMod p) = 0) :
    ∑ i ∈ t, a i = (inclusion p d ↑((∑ i ∈ t, (a i).val) / p)).2.2 := by
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff] at hz
  rw [inclusion_nat, Nat.mul_div_cancel' hz, Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val]

theorem block_descent_of_bound {k l : ℕ} (hp : 0 < p) (hd : 0 < d)
    (h : ∀ (a : ι → ZMod p × ZMod p × ZMod p) (S : Finset ι), l ≤ S.card →
      ∃ t ⊆ S, t.card = p ∧ ∑ i ∈ t, a i = 0)
    (a : ι → ZMod (p*d) × ZMod (p*d) × ZMod (p*d)) (S : Finset ι)
    (hs : l + p * k ≤ S.card) :
    ∃ (B : Finset (Finset ι)) (b : Finset ι → ZMod d × ZMod d × ZMod d),
      B.card = k + 1 ∧ (↑B : Set (Finset ι)).PairwiseDisjoint id ∧
      (∀ t ∈ B, t ⊆ S ∧ t.card = p) ∧
      (∀ t ∈ B, ∑ i ∈ t, a i = cubeInclusion p d (b t)) ∧
      ∀ T ⊆ B, ∑ t ∈ T, b t = 0 → ∑ i ∈ T.biUnion id, a i = 0 := by
  let : NeZero (p*d) := ⟨(Nat.mul_pos hp hd).ne'⟩
  let r (i : ι) : ZMod p × ZMod p × ZMod p :=
    ((a i).1.val, (a i).2.1.val, (a i).2.2.val)
  obtain ⟨B, hb, hdis, ha⟩ := extract_blocks hp r (h r) S k hs
  let f (x : ι → ZMod (p*d)) (t : Finset ι) : ZMod d :=
    ↑((∑ i ∈ t, (x i).val) / p)
  let b (t : Finset ι) :=
    (f (fun i => (a i).1) t, f (fun i => (a i).2.1) t, f (fun i => (a i).2.2) t)
  have lift (t : Finset ι) (hu : t ∈ B) : ∑ i ∈ t, a i = cubeInclusion p d (b t) := by
    have hr := (ha t hu).2.2
    simp only [r, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero] at hr
    simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    exact ⟨lift_block t _ hr.1, lift_block t _ hr.2.1, lift_block t _ hr.2.2⟩
  refine ⟨B, b, hb, hdis, fun t hu => ⟨(ha t hu).1, (ha t hu).2.1⟩, lift, ?_⟩
  intro T ht hz
  have hT : (↑T : Set (Finset ι)).PairwiseDisjoint id :=
    Set.Pairwise.mono (coe_subset.mpr ht) hdis
  rw [sum_biUnion hT]
  simp only [id]
  rw [sum_congr rfl (fun t hu => lift t (ht hu)), ← map_sum, hz, map_zero]

private theorem prime_budget (hp : p.Prime) (hd : 0 < d) :
    adBound 3 * p + p * (2 * adBound 3 * (d - 1)) ≤ 2 * adBound 3 * (p*d - 1) + 1 := by
  have h : (p - 1) + p * (d - 1) = p*d - 1 := by
    rw [Nat.mul_sub, Nat.mul_one]
    have := Nat.mul_le_mul_left p hd
    have hpos := hp.pos
    rw [Nat.mul_one] at this
    omega
  have h' : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
  calc
    _ ≤ adBound 3 * (2 * (p - 1)) + p * (2 * adBound 3 * (d - 1)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ h') _
    _ = 2 * adBound 3 * ((p - 1) + p * (d - 1)) := by ring
    _ ≤ _ := by rw [h]; omega

/-- Alon–Dubiner for every positive modulus, with a threshold arranged
to be stable under the block construction. -/
theorem composite_zero_strong {n : ℕ} (hn : 0 < n)
    (a : ι → ZMod n × ZMod n × ZMod n) (S : Finset ι)
    (hs : 2 * adBound 3 * (n - 1) + 1 ≤ S.card) :
    ∃ t ⊆ S, t.card = n ∧ ∑ i ∈ t, a i = 0 := by
  induction n using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨{i}, singleton_subset_iff.mpr hi, card_singleton _, Subsingleton.elim _ _⟩
    obtain ⟨p, hp, d, rfl⟩ := Nat.exists_prime_and_dvd h
    have hd : 0 < d := Nat.pos_of_mul_pos_left hn
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨B, b, hb, hdis, ha, _, hlift⟩ :=
      block_descent_of_bound hp.pos hd alonDubiner a S ((prime_budget hp hd).trans hs)
    obtain ⟨T, ht, hc, hz⟩ := ih d (lt_mul_of_one_lt_left hd hp.one_lt) hd b B hb.ge
    have hT : (↑T : Set (Finset ι)).PairwiseDisjoint id :=
      Set.Pairwise.mono (coe_subset.mpr ht) hdis
    refine ⟨T.biUnion id, biUnion_subset.mpr (fun t hu => (ha t (ht hu)).1), ?_, hlift T ht hz⟩
    rw [card_biUnion hT]
    simp only [id]
    rw [sum_const_nat (m := p) (fun t hu => (ha t (ht hu)).2),
      hc, mul_comm]

theorem composite_zero {n : ℕ} (hn : 0 < n)
    (a : ι → ZMod n × ZMod n × ZMod n) (S : Finset ι)
    (hs : 2 * adBound 3 * n ≤ S.card) :
    ∃ t ⊆ S, t.card = n ∧ ∑ i ∈ t, a i = 0 := by
  apply composite_zero_strong hn a S
  apply le_trans _ hs
  have h : 0 < 2 * adBound 3 := by decide
  calc
    _ ≤ 2 * adBound 3 * (n-1) + 2 * adBound 3 := Nat.add_le_add_left h _
    _ = _ := by rw [← Nat.mul_succ, show (n - 1).succ = n by omega]

theorem block_descent {k : ℕ} (hp : 0 < p) (hd : 0 < d)
    (a : ι → ZMod (p*d) × ZMod (p*d) × ZMod (p*d)) (S : Finset ι)
    (hs : 2 * adBound 3 * (p - 1) + 1 + p * k ≤ S.card) :
    ∃ (B : Finset (Finset ι)) (b : Finset ι → ZMod d × ZMod d × ZMod d),
      B.card = k + 1 ∧ (↑B : Set (Finset ι)).PairwiseDisjoint id ∧
      (∀ t ∈ B, t ⊆ S ∧ t.card = p) ∧
      (∀ t ∈ B, ∑ i ∈ t, a i = cubeInclusion p d (b t)) ∧
      ∀ T ⊆ B, ∑ t ∈ T, b t = 0 → ∑ i ∈ T.biUnion id, a i = 0 :=
  block_descent_of_bound hp hd (composite_zero_strong hp) a S hs

end UniformCount
