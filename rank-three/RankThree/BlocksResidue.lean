module

public import RankThree.Blocks

/-! Residues of projected zero sums and the first upper bound. -/

@[expose] public section
namespace RankThree

open Finset
variable {ι : Type} {p q A : ℕ}

/-- Reduce the last entry modulo p, without any coprimality assumption. -/
def project (x : ZMod p × ZMod p × ZMod (p*q)) : ZMod p × ZMod p × ZMod p :=
  (x.1, x.2.1, ZMod.castHom (Nat.dvd_mul_right p q) (ZMod p) x.2.2)

theorem project_sum (a : ι → ZMod p × ZMod p × ZMod (p*q)) (t : Finset ι) :
    project (∑ i ∈ t, a i) = ∑ i ∈ t, project (a i) := by
  apply Prod.ext
  · simp only [Prod.fst_sum, project]
  · apply Prod.ext
    · simp only [Prod.snd_sum, Prod.fst_sum, project]
    · simp only [Prod.snd_sum, project, map_sum]

/-- Multiplication by p embeds the cyclic kernel of order q. -/
def kernelInclusion (p q : ℕ) : ZMod q →+ ZMod p × ZMod p × ZMod (p*q) :=
  ZMod.lift q ⟨AddMonoidHom.mk'
    (fun n : ℤ => (0, 0, (p : ZMod (p*q)) * (n : ZMod (p*q))))
    (by intros; simp [mul_add]), by
      change (0, 0, (p : ZMod (p*q)) * ((q : ℤ) : ZMod (p*q))) = _
      rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]
      rfl⟩

theorem kernelInclusion_natCast (p q k : ℕ) :
    kernelInclusion p q k = (0, 0, ((p*k : ℕ) : ZMod (p*q))) := by
  rw [← Int.cast_natCast, kernelInclusion, ZMod.lift_coe]
  change (0, 0, (p : ZMod (p*q)) * ((k : ℤ) : ZMod (p*q))) = _
  rw [Int.cast_natCast, Nat.cast_mul]

/-- The kernel coordinate of a projected zero sum. -/
def blockResidue (a : ι → ZMod p × ZMod p × ZMod (p*q)) (t : Finset ι) : ZMod q :=
  (((∑ i ∈ t, a i).2.2.val / p : ℕ) : ZMod q)

variable {a : ι → ZMod p × ZMod p × ZMod (p*q)}
  {S : Finset ι} {B : Finset (Finset ι)}

theorem kernelInclusion_blockResidue (hp : 0 < p) (hq : 0 < q) (t : Finset ι)
    (hz : ∑ i ∈ t, project (a i) = 0) :
    kernelInclusion p q (blockResidue a t) = ∑ i ∈ t, a i := by
  have : NeZero (p*q) := ⟨(Nat.mul_pos hp hq).ne'⟩
  rw [← project_sum] at hz
  rw [blockResidue, kernelInclusion_natCast]
  generalize ∑ i ∈ t, a i = z at *
  have hd := congrArg Prod.snd (congrArg Prod.snd hz)
  change ZMod.castHom (Nat.dvd_mul_right p q) (ZMod p) z.2.2 = 0 at hd
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hd
  rw [Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]
  exact Prod.ext (congrArg Prod.fst hz).symm
    (Prod.ext (congrArg Prod.fst (congrArg Prod.snd hz)).symm rfl)

variable [DecidableEq ι]

theorem BlockPacking.sum_residues (hp : 0 < p) (hq : 0 < q)
    (hB : BlockPacking p (fun i => project (a i)) S B) :
    kernelInclusion p q (∑ t ∈ B, blockResidue a t) = ∑ i ∈ B.biUnion id, a i := by
  rw [map_sum, sum_biUnion hB.disjoint]
  exact sum_congr rfl fun t ht => kernelInclusion_blockResidue hp hq t (hB.zero t ht)

theorem BlockPacking.residues_free (hp : 0 < p) (hq : 0 < q)
    (hB : BlockPacking p (fun i => project (a i)) S B)
    (hfree : ∀ t ⊆ S, t.Nonempty → ∑ i ∈ t, a i ≠ 0)
    (C : Finset (Finset ι)) (hC : C ⊆ B) (hne : C.Nonempty) :
    ∑ t ∈ C, blockResidue a t ≠ 0 := by
  intro hz
  have h := hB.restrict hC
  have hc : (C.biUnion id).Nonempty := by
    rw [← card_pos, h.covered_card]
    exact Nat.mul_pos (card_pos.mpr hne) hp
  apply hfree _ h.covered hc
  rw [← h.sum_residues hp hq, hz, map_zero]

theorem BlockPacking.card_lt (hp : 0 < p) (hq : 0 < q)
    (hB : BlockPacking p (fun i => project (a i)) S B)
    (hfree : ∀ t ⊆ S, t.Nonempty → ∑ i ∈ t, a i ≠ 0) : B.card < q := by
  have : NeZero q := ⟨hq.ne'⟩
  by_contra! h
  rw [← ZMod.card q] at h
  obtain ⟨C, hC, hn, hz⟩ := force_of_card (blockResidue a) B h
  exact hB.residues_free hp hq hfree C hC hn hz

/-- Each disjoint block contributes one term in the cyclic kernel, so q
blocks force a zero sum. -/
theorem force_of_AD (hp : 0 < p) (hq : 0 < q)
    (hAD : ∀ S : Finset ι, A*p ≤ S.card →
      ∃ t ⊆ S, t.card = p ∧ ∑ i ∈ t, project (a i) = 0)
    (S : Finset ι) (hS : (q-1)*p + A*p ≤ S.card) :
    ∃ t ⊆ S, t.Nonempty ∧ ∑ i ∈ t, a i = 0 := by
  obtain ⟨B, hB, hrem⟩ := pack_blocks hp _ hAD S
  by_contra hn
  have hlt := hB.card_lt hp hq fun t ht he hz => hn ⟨t, ht, he, hz⟩
  have hle := Nat.mul_le_mul_right p (show B.card ≤ q-1 by omega)
  have := hB.count
  omega

theorem davenport_le_AD (hp : p.Prime) (hq : 1 ≤ q)
    (hAD : ∀ (a : Fin ((q-1)*p + A*p) → ZMod p × ZMod p × ZMod (p*q))
        (S : Finset (Fin ((q-1)*p + A*p))), A*p ≤ S.card →
      ∃ t ⊆ S, t.card = p ∧ ∑ i ∈ t, project (a i) = 0) :
    davenport (ZMod p × ZMod p × ZMod (p*q)) ≤ (q-1)*p + A*p := by
  apply davenport_le
  intro a
  obtain ⟨t, _, hne, hz⟩ := force_of_AD hp.pos hq (hAD a) univ (by simp)
  exact ⟨t, hne, hz⟩

end RankThree
