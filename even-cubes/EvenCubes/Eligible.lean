module

public import EvenCubes.Sieve
public import EvenCubes.Tail

/-! # Eligible residue classes

Amplify the sample by the product of the six head primes. This supplies
missing trials, without changing the density of any M-periodic predicate.
The sieve computes the exact joint distribution using division in ℚ.
-/

@[expose] public section
namespace EvenCubes.Eligible
open Finset Tail

def small (M : ℕ) := ({3,5} : Finset ℕ).filter fun p => p ∣ M
def large (M : ℕ) := M.primeFactors.filter fun p => 24 ≤ p
def powers (M : ℕ) := M.primeFactors.filter fun p => 7 ≤ p ∧ p^5 ∣ M
def hits (s : Finset ℕ) (x : ℕ) := s.filter fun p => p ∣ x
def mass (s : Finset ℕ) := ∑ p ∈ s, 1 / (p : ℚ)
def basic (M x : ℕ) : Prop := ∀ p ∈ small M, ¬ p ∣ x

def eligible (M x : ℕ) : Prop :=
  basic M x ∧ (∀ p ∈ powers M, ¬ p^5 ∣ x) ∧
    mass (hits (head.filter (· ∣ M)) x) + mass (hits (large M) x) ≤ 1/6

instance (M x : ℕ) : Decidable (basic M x) := by unfold basic; infer_instance
instance (M x : ℕ) : Decidable (eligible M x) := by unfold eligible; infer_instance

def base (M : ℕ) : ℚ := ∏ p ∈ small M, ((p : ℚ) - 1) / p

lemma base_lower (M : ℕ) : 8/15 ≤ base M := by
  have cases : small M = ∅ ∨ small M = {3} ∨ small M = {5} ∨ small M = {3,5} := by
    have hs : small M ∈ ({3,5} : Finset ℕ).powerset := mem_powerset.mpr (filter_subset ..)
    have e : ({3,5} : Finset ℕ).powerset = {∅, {3}, {5}, {3,5}} := by decide
    simpa [e] using hs
  unfold base
  rcases cases with h|h|h|h <;> rw [h] <;> norm_num

variable {M N d p q : ℕ}

lemma small_spec (h : p ∈ small M) : p.Prime ∧ p ∣ M ∧ p ≤ 5 := by
  obtain ⟨hp,hd⟩ := mem_filter.mp h
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl <;> exact ⟨by decide, hd, by decide⟩

lemma head_spec (h : p ∈ head) : p.Prime ∧ 7 ≤ p ∧ p ≤ 23 := by
  rw [← head_eq] at h
  exact ⟨(mem_filter.mp h).2, mem_Icc.mp (mem_filter.mp h).1⟩

lemma large_spec (h : p ∈ large M) : p.Prime ∧ p ∣ M ∧ 24 ≤ p := by
  obtain ⟨hp,hp'⟩ := mem_filter.mp h
  exact ⟨(Nat.mem_primeFactors.mp hp).1, (Nat.mem_primeFactors.mp hp).2.1, hp'⟩

lemma basic_count (hM : M ∣ N) (hd : d ∣ N) (hd0 : 0 < d)
    (h : ∀ p ∈ small M, ¬ p ∣ d) :
    (((range N).filter fun x => basic M x ∧ d ∣ x).card : ℚ) = N * base M / d := by
  have he := sieve N d (small M) ∅ hd hd0 (fun p hp =>
    ⟨(small_spec hp).1, dvd_trans (small_spec hp).2.1 hM, h p hp⟩)
  rw [div_mul_eq_mul_div] at he
  simpa [base,basic,and_comm] using he

lemma mask_count (hM : M ∣ N) (hh : ∀ p ∈ head, p ∣ N)
    (hd : d ∣ N) (hd0 : 0 < d)
    (h : ∀ p : ℕ, p.Prime → p ≤ 23 → ¬p ∣ d) {u : Finset ℕ} (hu : u ⊆ head) :
    (((range N).filter fun x => basic M x ∧ hits head x = u ∧ d ∣ x).card : ℚ) =
      N * base M * weight u / d := by
  have hs : ∀ p ∈ small M ∪ head, p.Prime ∧ p ∣ N ∧ ¬p ∣ d := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨ha,hb,hc⟩ := small_spec hp
      exact ⟨ha,dvd_trans hb hM,h p ha (by omega)⟩
    · exact ⟨(head_spec hp).1,hh p hp,h p (head_spec hp).1 (head_spec hp).2.2⟩
  have dis : Disjoint (small M) head := disjoint_left.mpr fun p hp hq =>
    (by have := (small_spec hp).2.2; have := (head_spec hq).2.1; omega)
  have he := sieve N d _ u hd hd0 hs
  rw [prod_union dis] at he
  have ep : (∏ p ∈ small M, (if p ∈ u then 1 else (p : ℚ) - 1) / p) = base M :=
    prod_congr rfl fun p hp => by rw [ite_eq_right (fun h => disjoint_left.mp dis hp (hu h))]
  rw [ep] at he
  have hit (x : ℕ) : hits head x = u ↔ ∀ p ∈ head, (p ∣ x ↔ p ∈ u) := by
    constructor
    · intro e p hp
      rw [← e]
      simp [hits,hp]
    · intro h
      ext p
      simp only [hits,mem_filter]
      exact ⟨fun ⟨hp,hx⟩ => (h p hp).mp hx, fun hp => ⟨hu hp,(h _ (hu hp)).mpr hp⟩⟩
  have pr (x : ℕ) : (basic M x ∧ hits head x = u ∧ d ∣ x) ↔
      (d ∣ x ∧ ∀ p ∈ small M ∪ head, (p ∣ x ↔ p ∈ u)) := by
    rw [hit, Finset.forall_mem_union]
    have e : (∀ p ∈ small M, (p ∣ x ↔ p ∈ u)) ↔ basic M x := by
      unfold basic
      apply forall_congr'
      intro p
      apply forall_congr'
      intro hp
      simp [show p ∉ u from fun h => disjoint_left.mp dis hp (hu h)]
    rw [e]
    tauto
  rw [filter_congr (fun x _ => pr x), he]
  unfold weight
  ring

lemma reciprocal_loss (hM : M ∣ N) (hh : ∀ p ∈ head, p ∣ N)
    (hm : 0 < (N : ℚ) * base M) :
    (((range N).filter fun x => basic M x ∧
      1/6 < mass (hits head x) + mass (hits (large M) x)).card : ℚ) <
        N * base M / 10 := by
  let S := (range N).filter fun x => basic M x ∧
      1/6 < mass (hits head x) + mass (hits (large M) x)
  have aux (u : Finset ℕ) (hu : u ∈ head.powerset) (d : ℕ) (hd : d ∣ N) (hd0 : 0 < d)
      (h : ∀ p : ℕ, p.Prime → p ≤ 23 → ¬p ∣ d) (T : Finset ℕ)
      (ht : ∀ x ∈ T, x ∈ S ∧ hits head x = u ∧ d ∣ x) :
      (T.card : ℚ) ≤ N * base M * weight u / d := by
    rw [← mask_count hM hh hd hd0 h (mem_powerset.mp hu)]
    gcongr
    intro x hx
    obtain ⟨hx',he⟩ := ht x hx
    obtain ⟨hl,hb,_⟩ := mem_filter.mp hx'
    exact mem_filter.mpr ⟨hl,hb,he⟩
  have no (p : ℕ) (hp : p ∈ large M) (r : ℕ) (hr : r.Prime) (hr' : r ≤ 23) : ¬r ∣ p := by
    rw [Nat.prime_dvd_prime_iff_eq hr (large_spec hp).1]
    have := (large_spec hp).2.2
    omega
  apply exceptional_count S (large M) (hits head) (hits (large M))
    (fun _ hp => ⟨(large_spec hp).1,(large_spec hp).2.2⟩)
    (fun _ _ => filter_subset ..) (fun _ _ => filter_subset ..) _ hm
  · intro u hu
    simpa using aux u hu 1 (one_dvd _) (by decide) (fun _ hp _ => hp.not_dvd_one)
      (S.filter fun x => hits head x = u) (fun x hx =>
        ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2,one_dvd _⟩)
  · intro u hu p hp
    obtain ⟨hp',hd,_⟩ := large_spec hp
    exact aux u hu p (dvd_trans hd hM) hp'.pos (no p hp) _ fun x hx =>
      ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1,(mem_filter.mp (mem_filter.mp hx).2.2).2⟩
  · intro u hu p hp q hq hn
    obtain ⟨hp',hd,_⟩ := large_spec hp
    obtain ⟨hq',he,_⟩ := large_spec hq
    have co := hp'.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hp' hq').mp (Ne.symm hn))
    rw [div_div, ← Nat.cast_mul]
    refine aux u hu _ (dvd_trans (co.mul_dvd_of_dvd_of_dvd hd he) hM)
      (Nat.mul_pos hp'.pos hq'.pos) ?_ _ ?_
    · intro r hr hr'
      rw [hr.dvd_mul]
      exact not_or.mpr ⟨no p hp r hr hr', no q hq r hr hr'⟩
    · intro x hx
      obtain ⟨hx,he,hp,hq⟩ := mem_filter.mp hx
      exact ⟨hx,he,co.mul_dvd_of_dvd_of_dvd (mem_filter.mp hp).2 (mem_filter.mp hq).2⟩
  · exact fun _ hx => (mem_filter.mp hx).2.2

lemma power_loss (hM : M ∣ N) (hm : 0 < (N : ℚ) * base M) :
    (((range N).filter fun x => basic M x ∧ ∃ p ∈ powers M, p^5 ∣ x).card : ℚ) <
        N * base M / 1000 := by
  let T := fun p : ℕ => (range N).filter fun x => basic M x ∧ p^5 ∣ x
  have hsub : ((range N).filter fun x => basic M x ∧ ∃ p ∈ powers M, p^5 ∣ x) ⊆
      (powers M).biUnion T := by
    intro x hx
    obtain ⟨hl,hb,p,hp,hd⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hl,hb,hd⟩⟩
  have hle := (card_le_card hsub).trans card_biUnion_le
  apply lt_of_le_of_lt (Nat.cast_le.mpr hle)
  rw [Nat.cast_sum, ← mul_one_div]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left
    (fifth_power_tail (powers M) (fun _ hp => (mem_filter.mp hp).2.1)) hm)
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hpf,h7,hd⟩ := mem_filter.mp hp
  have hpr := (Nat.mem_primeFactors.mp hpf).1
  rw [mul_one_div, ← Nat.cast_pow]
  apply le_of_eq
  apply basic_count hM (dvd_trans hd hM) (pow_pos hpr.pos _)
  intro q hq h
  obtain ⟨hq',_,h5⟩ := small_spec hq
  have := (Nat.prime_dvd_prime_iff_eq hq' hpr).mp (hq'.dvd_of_dvd_pow h)
  omega

lemma periodic (M : ℕ) : Function.Periodic (eligible M) M := by
  intro x
  have aux (s : Finset ℕ) (h : ∀ p ∈ s, p ∣ M) : hits s (x + M) = hits s x :=
    filter_congr fun p hp => (Nat.dvd_add_iff_left (h p hp)).symm
  have hb : basic M (x+M) ↔ basic M x := by
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    exact not_congr (Nat.dvd_add_iff_left (small_spec hp).2.1).symm
  unfold eligible
  rw [aux _ (fun _ hp => (mem_filter.mp hp).2),aux _ (fun _ hp => (large_spec hp).2.1),hb]
  have he : (∀ p ∈ powers M, ¬p^5 ∣ x+M) ↔ (∀ p ∈ powers M, ¬p^5 ∣ x) :=
    forall_congr' fun p => forall_congr' fun hp =>
      not_congr (Nat.dvd_add_iff_left (mem_filter.mp hp).2.2).symm
  simp [he]

/-- Lemma 2. The density bound holds even at M = 1. -/
theorem density (M : ℕ) (hM : 0 < M) :
    899/1000 * (((range M).filter (basic M)).card : ℚ) ≤
      ((range M).filter (eligible M)).card := by
  let k := ∏ p ∈ head, p
  let N := M * k
  have hk : 0 < k := prod_pos fun _ hp => (head_spec hp).1.pos
  have hn : M ∣ N := dvd_mul_right ..
  have hN : 0 < N := Nat.mul_pos hM hk
  have hm : 0 < (N : ℚ) * base M :=
    mul_pos (by positivity) (lt_of_lt_of_le (by norm_num) (base_lower M))
  have hh : ∀ p ∈ head, p ∣ N := fun p hp =>
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun x => x) hp) _
  have hbase (n : ℕ) (h : M ∣ n) :
      (((range n).filter (basic M)).card : ℚ) = n * base M := by
    simpa using basic_count h (one_dvd _) (by decide)
      (fun _ hp => (small_spec hp).1.not_dvd_one)
  have hb := reciprocal_loss hn hh hm
  have hp := power_loss hn hm
  have claim : 899/1000 * ((N : ℚ) * base M) ≤
      ((range N).filter (eligible M)).card := by
    apply eligible_mass _ hb hp
    rw [← hbase N hn, ← Nat.cast_add, ← Nat.cast_add]
    apply Nat.cast_le.mpr
    refine le_trans ?_ (Nat.add_le_add_right (card_union_le ..) _)
    refine le_trans ?_ (card_union_le ..)
    apply card_le_card
    intro x hx
    obtain ⟨hlt,hbasic⟩ := mem_filter.mp hx
    by_cases h : ∃ p ∈ powers M, p^5 ∣ x
    · exact mem_union_right _ (mem_filter.mpr ⟨hlt,hbasic,h⟩)
    push Not at h
    apply mem_union_left
    by_cases hs : 1/6 < mass (hits head x) + mass (hits (large M) x)
    · exact mem_union_right _ (mem_filter.mpr ⟨hlt,hbasic,hs⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨hlt,hbasic,h, le_trans ?_ (le_of_not_gt hs)⟩)
    apply add_le_add_left
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro p hp'
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp').1).1,(mem_filter.mp hp').2⟩
  unfold N at claim
  rw [count_periods _ _ _ (periodic M), Nat.cast_mul, Nat.cast_mul] at claim
  rw [hbase M (dvd_refl M)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (k : ℚ))
  convert claim using 1
  ring

end EvenCubes.Eligible
