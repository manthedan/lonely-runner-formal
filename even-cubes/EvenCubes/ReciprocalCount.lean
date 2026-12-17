module

public import EvenCubes.Reciprocal

/-! # Counting conditional tests including five -/

@[expose] public section
namespace EvenCubes.Reciprocal
open Finset Eligible Tail

def trial (b : Bool) (x : ℕ) := 5 ∣ x ↔ b = true

instance (b : Bool) (x : ℕ) : Decidable (trial b x) := by unfold trial; infer_instance

def prob (b : Bool) : ℚ := if b then 1/5 else 4/5

variable {L M d p : ℕ}

lemma prime_dvd (hM : ∀ p ∈ primes L, p^5 ∣ M) (hp : p ∈ primes L) : p ∣ M :=
  (dvd_pow_self p (by decide : 5 ≠ 0)).trans (hM p hp)

private lemma mask_trial (hL : 23 ≤ L) (hM : ∀ p ∈ primes L, p^5 ∣ M)
    (b : Bool) {u : Finset ℕ} (hu : u ⊆ head)
    (hd : d ∣ M) (hd0 : 0 < d) (h : ∀ p : ℕ, p.Prime → p ≤ 23 → ¬p ∣ d) :
    (((range M).filter fun x => trial b x ∧ hits head x = u ∧ d ∣ x).card : ℚ) =
      M * prob b * weight u / d := by
  let v := if b then insert 5 u else u
  have hn : 5 ∉ head := by decide
  have h5 : 5 ∈ v ↔ b = true := by
    cases b <;> simp [v, show 5 ∉ u from fun h => hn (hu h)]
  have hv (p : ℕ) (hp : p ∈ head) : p ∈ v ↔ p ∈ u := by
    have hne : p ≠ 5 := fun he => hn (he ▸ hp)
    cases b <;> simp [v,hne]
  have hm (p : ℕ) (hp : p ∈ insert 5 head) : p.Prime ∧ p ∣ M ∧ ¬p ∣ d := by
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨by decide,prime_dvd hM (five_mem hL),h _ (by decide) (by decide)⟩
    exact ⟨(head_spec hp).1,prime_dvd hM (head_mem hL hp),h _ (head_spec hp).1 (head_spec hp).2.2⟩
  have hit (x : ℕ) : hits head x = u ↔ ∀ p ∈ head, (p ∣ x ↔ p ∈ v) := by
    constructor
    · intro e p hp
      rw [hv p hp, ← e]
      simp [hits,hp]
    · intro h
      ext p
      simp only [hits,mem_filter]
      exact ⟨fun ⟨hp,hx⟩ => (hv p hp).mp ((h p hp).mp hx),
        fun hp => ⟨hu hp,(h _ (hu hp)).mpr ((hv _ (hu hp)).mpr hp)⟩⟩
  have pr (x : ℕ) : (trial b x ∧ hits head x = u ∧ d ∣ x) ↔
      (d ∣ x ∧ ∀ p ∈ insert 5 head, (p ∣ x ↔ p ∈ v)) := by
    rw [hit, forall_mem_insert, h5, trial]
    tauto
  rw [filter_congr (fun x _ => pr x), sieve M d _ v hd hd0 hm, prod_insert hn]
  have e : (∏ p ∈ head, (if p ∈ v then 1 else (p : ℚ) - 1) / p) = weight u :=
    prod_congr rfl fun p hp => by simp only [hv p hp]
  simp only [e, h5]
  cases b <;> norm_num [prob] <;> ring

theorem reciprocal_bad (hL : 23 ≤ L) (hM : ∀ p ∈ primes L, p^5 ∣ M)
    (b : Bool) (c : ℚ) :
    (((range M).filter fun x => trial b x ∧
      c < mass (hits ((primes L).erase 5) x)).card : ℚ) ≤ M * prob b * maskLoss c := by
  let S := (range M).filter fun x => trial b x ∧ c < mass (hits ((primes L).erase 5) x)
  have aux (u : Finset ℕ) (hu : u ∈ head.powerset) (d : ℕ) (hd : d ∣ M) (hd0 : 0 < d)
      (h : ∀ p : ℕ, p.Prime → p ≤ 23 → ¬p ∣ d) (T : Finset ℕ)
      (ht : ∀ x ∈ T, x ∈ S ∧ hits head x = u ∧ d ∣ x) :
      (T.card : ℚ) ≤ M * prob b * weight u / d := by
    rw [← mask_trial hL hM b (mem_powerset.mp hu) hd hd0 h]
    gcongr
    intro x hx
    obtain ⟨hx',he⟩ := ht x hx
    obtain ⟨hl,hb,_⟩ := mem_filter.mp hx'
    exact mem_filter.mpr ⟨hl,hb,he⟩
  have no (p : ℕ) (hp : p ∈ tail L) (r : ℕ) (hr : r.Prime) (hr' : r ≤ 23) : ¬r ∣ p := by
    rw [Nat.prime_dvd_prime_iff_eq hr (tail_spec hp).1]
    have := (tail_spec hp).2
    omega
  apply conditional_loss S L
  · intro u hu
    simpa using aux u hu 1 (one_dvd _) (by decide) (fun _ hp _ => hp.not_dvd_one)
      (S.filter fun x => hits head x = u) (fun x hx =>
        ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2,one_dvd _⟩)
  · intro u hu p hp
    exact aux u hu p (prime_dvd hM (mem_filter.mp hp).1) (tail_spec hp).1.pos (no p hp) _
      fun x hx => ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1,(mem_filter.mp (mem_filter.mp hx).2.2).2⟩
  · intro u hu p hp q hq hn
    have hp' := (tail_spec hp).1
    have hq' := (tail_spec hq).1
    have co := hp'.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hp' hq').mp (Ne.symm hn))
    rw [div_div, ← Nat.cast_mul]
    refine aux u hu _ (co.mul_dvd_of_dvd_of_dvd (prime_dvd hM (mem_filter.mp hp).1)
      (prime_dvd hM (mem_filter.mp hq).1)) (Nat.mul_pos hp'.pos hq'.pos) ?_ _ ?_
    · intro r hr hr'
      rw [hr.dvd_mul]
      exact not_or.mpr ⟨no p hp r hr hr', no q hq r hr hr'⟩
    · intro x hx
      obtain ⟨hx,he,hp,hq⟩ := mem_filter.mp hx
      exact ⟨hx,he,co.mul_dvd_of_dvd_of_dvd (mem_filter.mp hp).2 (mem_filter.mp hq).2⟩
  · intro x hx
    rw [← split_mass hL]
    exact (mem_filter.mp hx).2.2

end EvenCubes.Reciprocal
