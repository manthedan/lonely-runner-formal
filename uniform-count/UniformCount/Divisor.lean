module

public import UniformCount.Asymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An unconditional uniform Davenport estimate when q is a power of a
prime having a large power dividing n. No restriction on the size of q. -/

public section
namespace UniformCount
open Finset

/-- Compress c-term blocks in all three coordinates, leaving the ratio
between the two distinct invariant factors unchanged. -/
theorem davenport_divisor {c d e : ℕ} (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    davenport (ZMod (c*d) × ZMod (c*d) × ZMod (c*e)) ≤
      2 * 10^114 * (c-1) + 1 + c * (davenport (ZMod d × ZMod d × ZMod e) - 1) := by
  let W := ZMod d × ZMod d × ZMod e
  let k := davenport W
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero e := ⟨he.ne'⟩
  have : NeZero (c*d) := ⟨(Nat.mul_pos hc hd).ne'⟩
  have : NeZero (c*e) := ⟨(Nat.mul_pos hc he).ne'⟩
  let j : W →+ ZMod (c*d) × ZMod (c*d) × ZMod (c*e) :=
    { toFun := fun t => ((inclusion c d t.1).2.2, (inclusion c d t.2.1).2.2,
        (inclusion c e t.2.2).2.2)
      map_zero' := by simp
      map_add' := by intros; simp [W] }
  let r := 2 * 10^114 * (c-1) + 1 + c * (k - 1)
  apply davenport_le
  intro a
  let v (i : Fin r) : ZMod c × ZMod c × ZMod c :=
    ((a i).1.val, (a i).2.1.val, (a i).2.2.val)
  obtain ⟨B, hb, hdis, ha⟩ := extract_blocks hc v (composite_zero_strong hc v) univ (k-1)
    (by rw [card_univ, Fintype.card_fin, show adBound 3 = 10^114 by decide])
  have hk : 0 < k := by
    obtain ⟨t, ht, _⟩ := davenport_forces (fun _ : Fin k => (0 : W))
    obtain ⟨i, _⟩ := ht
    exact Nat.zero_lt_of_lt i.isLt
  let E : Fin k ↪ Finset (Fin r) :=
    (equivFinOfCardEq (show B.card = k by omega)).symm.toEmbedding.trans
      (Function.Embedding.subtype _)
  have hE (i : Fin k) : E i ∈ B :=
    ((equivFinOfCardEq (show B.card = k by omega)).symm i).property
  let b (t : Finset (Fin r)) : W :=
    (↑((∑ i ∈ t, (a i).1.val) / c), ↑((∑ i ∈ t, (a i).2.1.val) / c),
      ↑((∑ i ∈ t, (a i).2.2.val) / c))
  have lift (i : Fin k) : ∑ u ∈ E i, a u = j (b (E i)) := by
    have h := (ha _ (hE i)).2.2
    simp only [v, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero] at h
    simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    exact ⟨lift_block _ _ h.1, lift_block _ _ h.2.1, lift_block _ _ h.2.2⟩
  obtain ⟨T, ht, hz⟩ := davenport_forces (fun i => b (E i))
  have hsub : T.map E ⊆ B := by
    intro t h
    obtain ⟨i, _, rfl⟩ := mem_map.mp h
    exact hE i
  have hu : (↑(T.map E) : Set (Finset (Fin r))).PairwiseDisjoint id :=
    Set.Pairwise.mono (coe_subset.mpr hsub) hdis
  refine ⟨(T.map E).biUnion id, ht.map.biUnion (fun t h =>
    card_pos.mp ((ha t (hsub h)).2.1.symm ▸ hc)), ?_⟩
  rw [sum_biUnion hu, sum_map]
  simp only [id]
  rw [sum_congr rfl (fun i _ => lift i), ← map_sum, hz, map_zero]

theorem divisor_error (c d q : ℕ) (hc : 0 < c) (hd : 0 < d) (hq : 0 < q)
    (h : (davenport (ZMod d × ZMod d × ZMod (d*q)) : ℝ) =
      (d : ℝ) * q + 2*d - 2) :
    (davenport (ZMod (c*d) × ZMod (c*d) × ZMod (c*d*q)) : ℝ) ≤
      (c : ℝ)*d*q + 2*(c*d) - 2 + 2 * 10^114 * c := by
  have hdiv := davenport_divisor hc hd (Nat.mul_pos hd hq)
  rw [← Nat.mul_assoc] at hdiv
  apply (Nat.cast_le.mpr hdiv).trans
  let X := davenport (ZMod d × ZMod d × ZMod (d*q))
  have hx : 1 ≤ X := by
    have := lower_bound d q hd hq
    have := Nat.mul_pos hd hq
    unfold X
    omega
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_sub hc, Nat.cast_sub hx,
    Nat.cast_one, h]
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  linarith

theorem shared_power (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ (p k j n : ℕ), p.Prime → D ≤ p^k → 0 < n → p^k ∣ n →
      let q := p^j
      (n : ℝ) * q + 2*n - 2 ≤ (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) ∧
      (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) ≤
        (n : ℝ) * q + 2*n - 2 + ε*n := by
  obtain ⟨D, hD⟩ := surplus_cutoff (2 * 10^114) ε hε
  refine ⟨D, ?_⟩
  intro p k j n hp hk hn hd q
  have hq : 0 < q := pow_pos hp.pos _
  refine ⟨real_lower n q hn hq, ?_⟩
  obtain ⟨c, hc⟩ := hd
  rw [mul_comm] at hc
  subst n
  have hc := Nat.pos_of_mul_pos_right hn
  have hu := divisor_error c (p^k) q hc (pow_pos hp.pos _) hq (equal_powers p k j hp)
  rw [Nat.cast_mul]
  apply hu.trans
  apply add_le_add_right
  have hmul := mul_le_mul_of_nonneg_right (hD _ hk) (Nat.cast_nonneg c)
  linarith [show 0 ≤ ε * (c : ℝ) * ↑(p^k : ℕ) by positivity]

theorem cube_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 3 * (n : ℝ) - 2 ≤ (davenport (ZMod n × ZMod n × ZMod n) : ℝ) ∧
      (davenport (ZMod n × ZMod n × ZMod n) : ℝ) ≤ 3 * (n : ℝ) - 2 + ε*n := by
  obtain ⟨D, hD⟩ := shared_power ε hε
  obtain ⟨N, hN⟩ := large_divisor D
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨p, k, c, hp, hk, hc, rfl⟩ := hN n hn
  have h := hD p k 0 _ hp hk (Nat.mul_pos hc (pow_pos hp.pos k)) (dvd_mul_left _ _)
  simp only [pow_zero, Nat.cast_one, mul_one] at h
  rw [show 3 * (↑(c * p ^ k : ℕ) : ℝ) = ↑(c * p ^ k : ℕ) + 2 * (↑(c * p ^ k : ℕ) : ℝ)
    by ring]
  generalize c * p ^ k = t at h ⊢
  rw [show t * p ^ 0 = t by simp] at h
  exact h

end UniformCount
