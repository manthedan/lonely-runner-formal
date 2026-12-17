module

public import EvenCubes.Rows

/-! # Candidate first steps in §5

Separate the odd part of the modulus from its power of two. For an
order prime to three, the initial test retains at least four fifths of
the odd part. The reciprocal and power conditions retain at least
899/1000 of those classes. The CRT then supplies the parity factor 1/2.
-/

@[expose] public section

namespace EvenCubes.First

open Finset Eligible Marking

variable {M D k x : ℕ} [NeZero M] [NeZero D]

private theorem initial_lower (h3 : ¬ 3 ∣ D) :
    4 * D ≤ 5 * #(initial D) := by
  have hd := Nat.gcd_dvd_left D 15
  have hc : (D.gcd 15).Coprime 3 :=
    ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr fun h => h3 (h.trans hd)).symm
  have h5 : D.gcd 15 ∣ 5 :=
    hc.dvd_of_dvd_mul_left (show D.gcd 15 ∣ 3 * 5 from Nat.gcd_dvd_right D 15)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 with he | he
  · simp [initial, he, ZMod.card]
    omega
  · rw [he] at hd
    let V : Finset (ZMod 5) := univ.erase 0
    have hi : initial D = lift V := by
      ext i
      unfold V
      rw [initial, mem_filter, and_iff_right (mem_univ _), he, mem_lift,
        mem_erase, and_iff_left (mem_univ _), ZMod.cast_eq_val,
        (show Nat.Prime 5 by decide).coprime_iff_not_dvd, ne_eq, ZMod.natCast_eq_zero_iff]
    have h := periodic_count (F := (univ : Finset (ZMod D))) (d := 1)
      (by intro i j; simp) hd (by simp) V
    rw [univ_inter, ← hi, card_univ, ZMod.card, show #V = 4 by simp [V,ZMod.card]] at h
    exact h.ge

private theorem odd_part_density (h3 : ¬ 3 ∣ D) :
    2 * D < 3 * #(eligibleClasses D) := by
  have := initial_lower h3
  have := eligibleClasses_density (M := D)
  have := NeZero.pos D
  omega

private theorem eligible_cast (hx : (x : ZMod D) ∈ eligibleClasses D) : eligible D x := by
  have h := mem_eligibleClasses.mp hx
  rwa [ZMod.val_natCast,(Eligible.periodic _).map_mod_nat] at h

omit [NeZero M] [NeZero D] in
private theorem odd_dvd (he : M = 2^k * D) {a : ℕ} (ho : Odd a) (hd : a ∣ M) : a ∣ D :=
  ((Nat.coprime_two_right.mpr ho).pow_right k).dvd_of_dvd_mul_left (he ▸ hd)

omit [NeZero M] in
/-- All the eligibility tests have odd moduli, including the fifth-power tests. -/
private theorem eligible_full (he : M = 2^k * D) (hx : eligible D x) : eligible M x := by
  have odd {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) : Odd p := hp.odd_of_ne_two (by omega)
  refine ⟨fun p hp => hx.1 p ?_, fun p hp => hx.2.1 p ?_, le_trans ?_ hx.2.2⟩
  · obtain ⟨h,hp⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨h, odd_dvd he ?_ hp⟩
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> decide
  · obtain ⟨h,h7,hd⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors h
    have ho := odd hpr (by omega)
    exact mem_filter.mpr ⟨hpr.mem_primeFactors' (odd_dvd he ho (Nat.dvd_of_mem_primeFactors h)),
      h7, odd_dvd he ho.pow hd⟩
  · apply add_le_add
    · refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ?_)
        fun _ _ _ => by positivity
      intro p hp
      obtain ⟨h,hd⟩ := mem_filter.mp hp
      obtain ⟨hpr,h7,_⟩ := head_spec h
      exact mem_filter.mpr ⟨h, odd_dvd he (odd hpr (by omega)) hd⟩
    · refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ?_)
        fun _ _ _ => by positivity
      intro p hp
      obtain ⟨hpr,hd,h24⟩ := large_spec hp
      exact mem_filter.mpr ⟨hpr.mem_primeFactors' (odd_dvd he (odd hpr (by omega)) hd),h24⟩

/-- An odd, symmetric set of eligible steps with density strictly above
one third, together with the arithmetic inputs to the profile argument. -/
theorem classes (h2 : 2 ∣ M) (h3 : ¬ 3 ∣ M) :
    ∃ E : Finset (ZMod M), M < 3 * #E ∧ (∀ u ∈ E, -u ∈ E) ∧
      ∀ x : ℕ, (x : ZMod M) ∈ E → Odd x ∧ eligible M x ∧
        (x.gcd M).Coprime 30 ∧ mass (x.gcd M).primeFactors ≤ 1 / 6 := by
  obtain ⟨e,d,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne M)
  let : NeZero d := ⟨ho.pos.ne'⟩
  have hd : d ∣ M := (dvd_mul_left d (2^e)).trans (dvd_of_eq he.symm)
  let F : Finset (ZMod M) := lift (eligibleClasses d)
  let E : Finset (ZMod M) := F ∩ lift ({1} : Finset (ZMod 2))
  refine ⟨E, ?_, ?_, ?_⟩
  · have hf : d * #F = #(eligibleClasses d) * M := by
      simpa only [univ_inter,card_univ,ZMod.card] using
        periodic_count (F := (univ : Finset (ZMod M))) (d := 1)
          (by intro i j; simp) hd (by simp) (eligibleClasses d)
    have hc : 2 * #E = #F := by
      simpa only [card_singleton,one_mul] using
        periodic_count (periodic_lift hd (eligibleClasses d)) h2
          (Nat.coprime_two_right.mpr ho) ({1} : Finset (ZMod 2))
    have h := Nat.mul_lt_mul_of_pos_right
      (odd_part_density (D := d) fun h => h3 (h.trans hd)) (NeZero.pos M)
    rw [mul_assoc 3, ← hf, ← hc, mul_assoc 2, mul_left_comm d 2] at h
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [mul_left_comm d 3]
    omega
  · intro u hu
    simp only [E, F, mem_inter, mem_lift, mem_singleton, ZMod.cast_neg hd, ZMod.cast_neg h2,
      neg_mem_eligibleClasses] at hu ⊢
    exact ⟨hu.1, by rw [hu.2]; decide⟩
  · intro x hx
    simp only [E, F, mem_inter, mem_lift, mem_singleton, ZMod.cast_natCast hd,
      ZMod.cast_natCast h2] at hx
    have hx' : Odd x := Nat.not_even_iff_odd.mp fun h =>
      one_ne_zero (hx.2.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h.two_dvd))
    have hdx := Nat.gcd_dvd_left x M
    have hgd := odd_dvd he (Odd.of_dvd_nat hx' hdx) (Nat.gcd_dvd_right x M)
    have hv : x.gcd M ∣ (x : ZMod d).val := by
      rw [← ZMod.natCast_eq_zero_iff,ZMod.natCast_val,ZMod.cast_natCast hgd,
        ZMod.natCast_eq_zero_iff]
      exact hdx
    exact ⟨hx',eligible_full he (eligible_cast hx.1),eligible_coprime ho hx.1 hgd hv,
      eligible_mass_bound ho hx.1 hgd hv⟩

end EvenCubes.First
