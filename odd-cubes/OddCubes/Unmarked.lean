module

public import OddCubes.Eligible
public import OddCubes.Marking

/-!
# Unmarked eligible classes (§§2, 3, 6)

Translate the sieve counts on the initial segment to residue classes and
combine the density estimate with the chronological marking argument.
-/

@[expose] public section

namespace OddCubes

open Finset Eligible

variable {M : ℕ}

/-- The first eligibility test is precisely coprimality to the part of
15 dividing the modulus. -/
theorem Eligible.basic_iff {x : ℕ} : basic M x ↔ (M.gcd 15).Coprime x := by
  constructor
  · intro hb
    by_contra h
    obtain ⟨p, hp, hd, hx⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    apply hb p _ hx
    have h15 := dvd_trans hd (Nat.gcd_dvd_right M 15)
    rw [show 15 = 3 * 5 by rfl, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by decide),
      Nat.prime_dvd_prime_iff_eq hp (by decide)] at h15
    exact mem_filter.mpr ⟨by simpa using h15, dvd_trans hd (Nat.gcd_dvd_left M 15)⟩
  · intro hc p hp
    have h15 : p ∣ 15 := by
      have ht := (mem_filter.mp hp).1
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl <;> decide
    exact (small_spec hp).1.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left (Nat.dvd_gcd (small_spec hp).2.1 h15) hc)

variable [NeZero M]

/-- Eligible residue classes, including the singleton modulus case. -/
def eligibleClasses (M : ℕ) [NeZero M] : Finset (ZMod M) :=
  univ.filter fun u ↦ Eligible.eligible M u.val

@[simp] theorem mem_eligibleClasses {u : ZMod M} :
    u ∈ eligibleClasses M ↔ Eligible.eligible M u.val := by simp [eligibleClasses]

theorem eligibleClasses_subset_initial : eligibleClasses M ⊆ Marking.initial M := by
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _, basic_iff.mp (mem_eligibleClasses.mp hu).1⟩

/-- Negation preserves every divisibility test, including the prime powers. -/
@[simp] theorem neg_mem_eligibleClasses {u : ZMod M} :
    -u ∈ eligibleClasses M ↔ u ∈ eligibleClasses M := by
  have hd {p : ℕ} (hp : p ∣ M) : p ∣ (-u).val ↔ p ∣ u.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_val,
      ZMod.natCast_val, ZMod.cast_neg hp, neg_eq_zero]
  have he (s : Finset ℕ) (hs : ∀ p ∈ s, p ∣ M) : hits s (-u).val = hits s u.val :=
    filter_congr fun _ hp ↦ hd (hs _ hp)
  have hb : basic M (-u).val ↔ basic M u.val :=
    forall_congr' fun _ ↦ forall_congr' fun hp ↦ not_congr (hd (small_spec hp).2.1)
  have hp : (∀ p ∈ powers M, ¬p^5 ∣ (-u).val) ↔ (∀ p ∈ powers M, ¬p^5 ∣ u.val) :=
    forall_congr' fun _ ↦ forall_congr' fun h ↦ not_congr (hd (mem_filter.mp h).2.2)
  rw [mem_eligibleClasses, mem_eligibleClasses, eligible, eligible, hb, hp,
    he _ (fun _ h ↦ (mem_filter.mp h).2), he _ (fun _ h ↦ (large_spec h).2.1)]

open scoped Pointwise in
theorem neg_eligibleClasses : -eligibleClasses M = eligibleClasses M := by
  ext u
  simp only [Finset.mem_neg, neg_eq_iff_eq_neg, exists_eq_right, neg_mem_eligibleClasses]

theorem neg_mem_unmarked {A : Finset (ZMod M)} (ha : ∀ u ∈ A, -u ∈ A)
    {u : ZMod M} (hu : u ∈ eligibleClasses M \ A) : -u ∈ eligibleClasses M \ A := by
  obtain ⟨he, hn⟩ := mem_sdiff.mp hu
  exact mem_sdiff.mpr ⟨neg_mem_eligibleClasses.mpr he, fun h ↦ hn (by simpa using ha _ h)⟩

private theorem count_val (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun u : ZMod M ↦ P u.val).card = ((range M).filter P).card := by
  refine card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
  · intro u hu
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt u), (mem_filter.mp hu).2⟩
  · intro u _ v _ h
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ ↦ (n : ZMod M)) h
  · intro x hx
    obtain ⟨h, hp⟩ := mem_filter.mp hx
    have e := ZMod.val_natCast_of_lt (mem_range.mp h)
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, e.symm ▸ hp⟩, e⟩

theorem eligibleClasses_density :
    899 * (Marking.initial M).card ≤ 1000 * (eligibleClasses M).card := by
  have he : Marking.initial M = univ.filter fun u : ZMod M ↦ basic M u.val := by
    ext u
    simp [Marking.initial, basic_iff]
  rw [he, eligibleClasses, count_val (basic M), count_val (eligible M)]
  have h := Eligible.density M (NeZero.pos M)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num), mul_comm _ (1000 : ℚ)] at h
  exact_mod_cast h

/-- More than one third of the classes remain eligible and unmarked,
provided the local chronological restrictions from §§4–5 hold. -/
theorem unmarked_bound {A : Finset (ZMod M)} {τ : ZMod M → ℕ}
    (ha : A ⊆ eligibleClasses M) (ht : Marking.LocalTests A τ) :
    M < 3 * (eligibleClasses M \ A).card :=
  ht.unmarked (ha.trans eligibleClasses_subset_initial) eligibleClasses_density

end OddCubes
