module

public import CoprimeThirds.Definitions
public import CoprimeThirds.AltTransfer

/-!
# Covering permutations with a common divisor of the cycle lengths

If every cycle length is divisible by `p`, take a suitable power on each
cycle separately. The resulting permutation commutes with the original one,
and all its cycles have length exactly `p`. Conjugating it to a fixed model
places the original permutation in the centralizer of that model.
-/

public section

namespace CoprimeThirds

open Equiv Equiv.Perm Multiset

variable {n p : ℕ}

private theorem cycle_length_of_powers {τ : Perm (Fin n)} (hp : 0 < p) (ht : τ ^ p = 1)
    (hs : ∀ i : ℕ, 0 < i → i < p → (τ ^ i).supportFinset = τ.supportFinset) :
    ∀ i ∈ τ.cycleType, i = p := by
  intro i hi
  have hle := Nat.le_of_dvd hp ((dvd_of_mem_cycleType hi).trans (orderOf_dvd_of_pow_eq_one ht))
  have hpos : 0 < i := lt_trans zero_lt_one (one_lt_of_mem_cycleType hi)
  by_contra hne
  have he := hs i hpos (lt_of_le_of_ne hle hne)
  obtain ⟨c, t, rfl, hd, hc, hci⟩ := mem_cycleType_iff.mp hi
  have hcp : c ^ i = 1 := by rw [← hci, ← hc.orderOf, pow_orderOf_eq_one]
  rw [hd.commute.mul_pow, hcp, one_mul] at he
  have h := Finset.card_le_card (supportFinset_pow_subset t i)
  rw [he, hd.card_supportFinset_mul, hci] at h
  omega

/-- The power on a cycle of length `k * p` has full support and splits it
into cycles of length `p`. No primality hypothesis is needed. -/
private theorem split_cycle {σ : Perm (Fin n)} (hσ : σ.IsCycle) (hp : 2 ≤ p)
    (hd : p ∣ σ.supportFinset.card) :
    ∃ τ : Perm (Fin n), Commute σ τ ∧ τ.supportFinset = σ.supportFinset ∧ ∀ i ∈ τ.cycleType, i = p := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 < k := by
    have h := Finset.card_pos.mpr hσ.nonempty_supportFinset
    by_contra! hle
    rw [hk, show k = 0 by omega, mul_zero] at h
    omega
  have ho : orderOf σ = k * p := by rw [hσ.orderOf, hk, mul_comm]
  have hs (i : ℕ) (hi : 0 < i) (hlt : i < p) : ((σ ^ k) ^ i).supportFinset = σ.supportFinset := by
    rw [← pow_mul]
    exact hσ.supportFinset_pow_of_pos_of_lt_orderOf (Nat.mul_pos hk0 hi)
      (ho.symm ▸ Nat.mul_lt_mul_of_pos_left hlt hk0)
  have hsup : (σ ^ k).supportFinset = σ.supportFinset := by simpa using hs 1 (by decide) hp
  refine ⟨σ ^ k, (Commute.refl σ).pow_right k, hsup,
    cycle_length_of_powers (by omega) ?_ (fun i hi hlt ↦ (hs i hi hlt).trans hsup.symm)⟩
  rw [← pow_mul, ← ho, pow_orderOf_eq_one]

/-- Simultaneously split all nontrivial cycles, preserving their union. -/
theorem common_divisor_cycles (hp : 2 ≤ p) (σ : Perm (Fin n))
    (hd : ∀ i ∈ σ.cycleType, p ∣ i) :
    ∃ τ : Perm (Fin n), Commute σ τ ∧ τ.supportFinset = σ.supportFinset ∧ ∀ i ∈ τ.cycleType, i = p := by
  induction σ using cycle_induction_on with
  | base_one => exact ⟨1, Commute.refl _, rfl, by simp⟩
  | base_cycles σ hσ =>
    exact split_cycle hσ hp (hd _ (by rw [hσ.cycleType]; simp))
  | induction_disjoint σ π hdj _ ihσ ihπ =>
    rw [hdj.cycleType_mul] at hd
    obtain ⟨a, ha, hsa, hca⟩ := ihσ fun i hi ↦ hd i (mem_add.mpr (.inl hi))
    obtain ⟨b, hb, hsb, hcb⟩ := ihπ fun i hi ↦ hd i (mem_add.mpr (.inr hi))
    have hab : a.Disjoint b := by
      rw [disjoint_iff_disjoint_supportFinset, hsa, hsb]
      exact hdj.disjoint_supportFinset
    have hσb : σ.Disjoint b := by
      rw [disjoint_iff_disjoint_supportFinset, hsb]
      exact hdj.disjoint_supportFinset
    have hπa : π.Disjoint a := by
      rw [disjoint_iff_disjoint_supportFinset, hsa]
      exact hdj.symm.disjoint_supportFinset
    refine ⟨a * b, (ha.mul_right hσb.commute).mul_left (hπa.commute.mul_right hb), ?_, ?_⟩
    · rw [hab.supportFinset_mul, hdj.supportFinset_mul, hsa, hsb]
    · rw [hab.cycleType_mul]
      intro i hi
      exact (mem_add.mp hi).elim (hca i) (hcb i)

/-- When the divisor condition includes fixed points, the split permutation
has exactly `n / p` cycles, all of length `p`. -/
theorem common_divisor_cycleType (hp : 2 ≤ p) (hd : p ∣ n) (σ : Perm (Fin n))
    (hσ : ∀ i ∈ σ.partition.parts, p ∣ i) :
    ∃ τ : Perm (Fin n), Commute σ τ ∧ τ.cycleType = replicate (n / p) p := by
  have hall : σ.cycleType = σ.partition.parts := by
    rw [← filter_parts_partition_eq_cycleType]
    exact filter_eq_self.mpr fun i hi ↦ hp.trans (Nat.le_of_dvd
      (σ.partition.parts_pos hi) (hσ i hi))
  obtain ⟨τ, hc, hs, ht⟩ := common_divisor_cycles hp σ (by rwa [hall])
  have hsum : τ.cycleType.sum = n := by
    rw [sum_cycleType, hs, ← sum_cycleType, hall, σ.partition.parts_sum, Fintype.card_fin]
  refine ⟨τ, hc, eq_replicate.mpr ⟨?_, ht⟩⟩
  rw [eq_replicate_card.mpr ht, sum_replicate, nsmul_eq_mul, Nat.cast_id] at hsum
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (hsum.trans (Nat.div_mul_cancel hd).symm)

/-- A transposition fixing a moved point but moving its image witnesses
that the centralizer of a nonidentity permutation is proper. -/
private theorem centralizer_ne_top (hn : 3 ≤ n) {ρ : Perm (Fin n)} (hρ : ρ ≠ 1) :
    Subgroup.centralizer ({ρ} : Set (Perm (Fin n))) ≠ ⊤ := by
  obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp (mt supportFinset_eq_empty_iff.mp hρ)
  have ha' := mem_supportFinset_iff.mp ha
  have hpos : 0 < ({a, ρ a}ᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Finset.card_pair ha'.symm, Fintype.card_fin]
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  intro he
  have hm : swap (ρ a) b ∈ Subgroup.centralizer ({ρ} : Set (Perm (Fin n))) := he ▸
    Subgroup.mem_top _
  have h := congrArg (fun π : Perm (Fin n) ↦ π a) (Subgroup.mem_centralizer_singleton_iff.mp hm)
  change (swap (ρ a) b * ρ) a = (ρ * swap (ρ a) b) a at h
  rw [Perm.mul_apply, swap_apply_left, Perm.mul_apply,
    swap_apply_of_ne_of_ne ha'.symm (Ne.symm hb.1)] at h
  exact hb.2 h

/-- The repeated cycle length guarantees an odd permutation in the
centralizer. Thus this single subgroup also covers both halves of
any conjugacy class that splits in the alternating group. -/
theorem alt_divisor {n p : ℕ} (hn : 4 ≤ n) (hp : 2 ≤ p) (hd : p ∣ n) (hlt : p < n) :
    ∃ H : Subgroup (alternatingGroup (Fin n)), H ≠ ⊤ ∧ ∀ σ : alternatingGroup (Fin n),
      (∀ i ∈ (σ : Perm (Fin n)).partition.parts, p ∣ i) →
      ∃ g : alternatingGroup (Fin n), g * σ * g⁻¹ ∈ H := by
  have hsum : (replicate (n / p) p).sum = n := by
    rw [sum_replicate, nsmul_eq_mul, Nat.cast_id, Nat.div_mul_cancel hd]
  obtain ⟨ρ, hρ⟩ := (exists_with_cycleType_iff (Fin n) (m := replicate (n / p) p)).mpr
    ⟨by rw [hsum, Fintype.card_fin], fun i hi ↦ (eq_of_mem_replicate hi).symm ▸ hp⟩
  have hne : ρ ≠ 1 := by
    intro h
    rw [← hρ, h, cycleType_one, sum_zero] at hsum
    omega
  have ho : ¬ Subgroup.centralizer {ρ} ≤ alternatingGroup (Fin n) := by
    intro h
    have hcount := count_le_one_of_centralizer_le_alternating h p
    rw [hρ, count_replicate_self] at hcount
    have hmul := Nat.mul_le_mul_right p hcount
    rw [Nat.div_mul_cancel hd, one_mul] at hmul
    exact hlt.not_ge hmul
  obtain ⟨K,hK,hcover⟩ := alt_transfer _ (centralizer_ne_top (by omega) hne) ho
  refine ⟨K,hK,?_⟩
  intro σ hσ
  apply hcover
  obtain ⟨τ, hc, ht⟩ := common_divisor_cycleType hp hd σ hσ
  obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_of_cycleType_eq (ht.trans hρ.symm))
  exact ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr (hg ▸ (hc.conj g).eq)⟩

end CoprimeThirds
