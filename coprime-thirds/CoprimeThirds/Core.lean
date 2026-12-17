module

public import CoprimeThirds.LowerTail
public import CoprimeThirds.Shared

/-! An odd label with few nonprimitive partners.

Minimize the sum of the reciprocal primes hit. Separate the largest
summand m from the remaining load. On its hit, discard labels below t.
On its miss, charge a second hit using the conditional mean. Both
estimates interpolate linearly up to t = m. -/

@[expose] public section
namespace CoprimeThirds
open Finset

private lemma interpolate {a b N m t V q : ℝ} (hm : 0 < m)
    (hms : m ≤ 1/q) (ht : 0 ≤ t) (htm : t ≤ m) (hn : 0 < N)
    (ha : a + N*m*((q-1)*t/2) ≤ N*m)
    (hb : b*m ≤ N*(1-m)*V*t)
    (h : m + (1-m)*V - (q-1)*m^2/2 < 1/q) :
    a+b ≤ N*(1/q) ∧ (N*(1/q) ≤ a+b → m = 1/q ∧ a = N*m) := by
  constructor
  · apply le_of_mul_le_mul_right _ hm
    linarith only [mul_le_mul_of_nonneg_right ha hm.le, hb,
      mul_le_mul_of_nonneg_left h.le (mul_nonneg hn.le ht),
      mul_le_mul_of_nonneg_left hms (mul_nonneg hn.le (sub_nonneg.mpr htm))]
  intro he
  have ht0 : t = 0 := by
    by_contra! hne
    have ht' := lt_of_le_of_ne ht (Ne.symm hne)
    linarith only [mul_le_mul_of_nonneg_right ha hm.le, hb,
      mul_lt_mul_of_pos_left h (mul_pos hn ht'),
      mul_le_mul_of_nonneg_left hms (mul_nonneg hn.le (sub_nonneg.mpr htm)),
      mul_le_mul_of_nonneg_right he hm.le]
  rw [ht0, mul_zero] at hb
  have hb0 : b ≤ 0 := nonpos_of_mul_nonpos_left hb hm
  simp only [ht0, mul_zero, zero_div, add_zero] at ha
  have he' := mul_le_mul_of_nonneg_left hms hn.le
  exact ⟨le_antisymm hms (le_of_mul_le_mul_left (by linarith) hn), by linarith⟩

variable {α : Type} [DecidableEq α] {P : Finset ℕ} {U : Finset α}
  {E : ℕ → Finset α} {q : ℕ}

private lemma anchored (h : Trials P U E) (hq : 3 ≤ q) (ho : Odd q)
    (hP : ∀ p ∈ P, Odd p ∧ q ≤ p) {x : α} {p : ℕ} (hp : p ∈ P) (hx : x ∈ E p)
    (hmin : ∀ r ∈ P, x ∈ E r → p ≤ r)
    (Y : Finset α) (hy : Y ⊆ U) (hu : U.Nonempty) (hw : ∀ y ∈ Y, load P E x ≤ load P E y)
    (hs : ∀ y ∈ Y, ∃ r ∈ P, x ∈ E r ∧ y ∈ E r) :
    (Y.card : ℝ) ≤ U.card * (1 / (q:ℝ)) ∧
      (U.card * (1 / (q:ℝ)) ≤ Y.card → U ∩ E q ⊆ Y) := by
  let R := P.erase p
  let m := 1 / (p:ℝ)
  let t := min (load R E x) m
  let V := ∑ r ∈ R, (1 / (r:ℝ))^2
  have hqp := (hP _ hp).2
  have hp0 : 0 < p := by omega
  have hm : 0 < m := by unfold m; positivity
  have hms : m ≤ 1 / (q:ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (show 0 < q by omega)) (by exact_mod_cast hqp)
  have ht : 0 ≤ t := le_min (load_nonneg ..) hm.le
  have htm : t ≤ m := min_le_right ..
  have hv : V + m^2 < 1/(2*((q:ℝ)-1)) := by
    simpa only [← sum_erase_add _ _ hp, V, R, m] using variance_lt hq ho hP
  have he (y : α) (hy' : y ∈ Y) :
      m + load R E x ≤ (if y ∈ E p then m else 0) + load R E y := by
    have hh := hw y hy'
    rw [load_erase hp E x, ite_eq_left hx, load_erase hp E y] at hh
    exact hh
  have hb : ((Y \ E p).card : ℝ) * m ≤ U.card * (1-m)*V*t := by
    rw [← show ((U \ E p).card : ℝ) = U.card * (1-m) from h.card_miss hp]
    refine (h.miss hp).shared x _ (sdiff_subset_sdiff hy Subset.rfl) hm ?_ ?_ ?_
    · intro r hr hxr
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast hmin r (mem_erase.mp hr).2 hxr)
    · intro y hy'
      obtain ⟨hy',hn⟩ := mem_sdiff.mp hy'
      simpa only [ite_eq_right hn,zero_add] using he y hy'
    · intro y hy'
      obtain ⟨hy',hn⟩ := mem_sdiff.mp hy'
      obtain ⟨r,hr,hxr,hyr⟩ := hs y hy'
      exact ⟨r,mem_erase.mpr ⟨by rintro rfl; contradiction,hr⟩,hxr,hyr⟩
  have ha : ((Y ∩ E p).card : ℝ) + U.card*m*(((q:ℝ)-1)*t/2) ≤ U.card*m := by
    rw [← show ((U ∩ E p).card : ℝ) = U.card * m from h.card_hit hp]
    let B := (U ∩ E p).filter fun y => load R E y < t
    have hl : ((U ∩ E p).card : ℝ)*(((q:ℝ)-1)*t/2) ≤ B.card := by
      rcases ht.eq_or_lt with ht|ht
      · rw [← ht]; simp
      exact (h.hit hp).lower_tail hq ho (fun r hr => hP r (mem_erase.mp hr).2) ht (htm.trans hms)
    have hd : Disjoint (Y ∩ E p) B := by
      apply disjoint_left.mpr
      intro y hy' hyb
      obtain ⟨hy',hh⟩ := mem_inter.mp hy'
      have hw' := he y hy'
      rw [ite_eq_left hh] at hw'
      exact (not_lt_of_ge ((min_le_left ..).trans (le_of_add_le_add_left hw')))
        (mem_filter.mp hyb).2
    have hc := card_le_card (show (Y ∩ E p) ∪ B ⊆ U ∩ E p from
      union_subset (inter_subset_inter hy Subset.rfl) (filter_subset ..))
    rw [card_union_of_disjoint hd] at hc
    exact (add_le_add_right hl _).trans (by exact_mod_cast hc)
  have hc : ((Y ∩ E p).card : ℝ) + (Y \ E p).card = Y.card := by
    rw [add_comm]; exact_mod_cast card_sdiff_add_card_inter Y (E p)
  rw [← hc]
  have hu' : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hu
  obtain ⟨hl,hr⟩ := interpolate hm hms ht htm hu' ha hb (core_algebra_lt hq ho hm hms hv)
  refine ⟨hl, fun heq => ?_⟩
  obtain ⟨hmq,hcard⟩ := hr heq
  have hpq : p = q := by simpa [m,one_div] using hmq
  rw [← hpq]
  have heq' : Y ∩ E p = U ∩ E p := by
    apply eq_of_subset_of_card_le (inter_subset_inter hy Subset.rfl)
    exact Nat.cast_le (α := ℝ) |>.mp (by rw [h.card_hit hp]; exact hcard.ge)
  rw [← heq']
  exact inter_subset_left

theorem small_intersection {n : ℕ} [NeZero n] (he : 2 ∣ n)
    (hP : (oddPrimes n).Nonempty) (Y : Finset (ZMod n)) (hY : Y ⊆ odds n) (hy : Y.Nonempty) :
    ∃ x ∈ Y, (Y.filter fun y => ¬ Nat.Coprime (x.val.gcd y.val) n).card ≤
      n / (2 * (oddPrimes n).min' hP) ∧
      (n / (2 * (oddPrimes n).min' hP) ≤
        (Y.filter fun y => ¬ Nat.Coprime (x.val.gcd y.val) n).card →
        odds n ∩ hits n ((oddPrimes n).min' hP) ⊆ Y) := by
  let P := oddPrimes n
  let q := P.min' hP
  have hpo (p : ℕ) (hp : p ∈ P) : Odd p ∧ 3 ≤ p := by
    obtain ⟨hne,hh⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hh
    exact ⟨hpr.odd_of_ne_two hne, by have := hpr.two_le; omega⟩
  obtain ⟨ho,hq⟩ := hpo q (P.min'_mem hP)
  obtain ⟨x,hx,hw⟩ := Y.exists_min_image (load P (hits n)) hy
  refine ⟨x,hx,?_⟩
  let B := Y.filter fun y => ¬ Nat.Coprime (x.val.gcd y.val) n
  have hs : ∀ y ∈ B, ∃ p ∈ P, x ∈ hits n p ∧ y ∈ hits n p := by
    intro y hy
    obtain ⟨p,hp,hxy,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp (mem_filter.mp hy).2
    obtain ⟨hpx,hpy⟩ := Nat.dvd_gcd_iff.mp hxy
    have hne : p ≠ 2 := by
      rintro rfl
      exact (mem_filter.mp (hY hx)).2 hpx
    exact ⟨p,mem_erase.mpr ⟨hne,hp.mem_primeFactors hd (NeZero.ne _)⟩,
      mem_filter.mpr ⟨mem_univ _,hpx⟩,mem_filter.mpr ⟨mem_univ _,hpy⟩⟩
  have hmem : q ∈ P := P.min'_mem hP
  obtain ⟨hq2,hqmem⟩ := mem_erase.mp hmem
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hqmem
  have h2q := ((Nat.coprime_primes Nat.prime_two hpr).mpr hq2.symm).mul_dvd_of_dvd_of_dvd he hd
  have hpos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) h2q)
    (show 0 < 2*q by omega)
  change #B ≤ n / (2*q) ∧ (n / (2*q) ≤ #B → odds n ∩ hits n q ⊆ Y)
  rcases B.eq_empty_or_nonempty with h|⟨y,hy⟩
  · rw [h, card_empty]
    exact ⟨Nat.zero_le _, fun hle => False.elim (hpos.not_ge hle)⟩
  obtain ⟨p,hp,hpx,_⟩ := hs y hy
  let S := P.filter fun r => x ∈ hits n r
  have hS : S.Nonempty := ⟨p,mem_filter.mpr ⟨hp,hpx⟩⟩
  obtain ⟨hr,hrx⟩ := mem_filter.mp (S.min'_mem hS)
  have h := anchored (odds_trials he) hq ho (fun r hh => ⟨(hpo r hh).1,P.min'_le _ hh⟩)
    hr hrx (fun r hr hxr => S.min'_le _ (mem_filter.mpr ⟨hr,hxr⟩)) B
    ((filter_subset ..).trans hY) (⟨x,hY hx⟩) (fun y hy => hw y (mem_filter.mp hy).1) hs
  have hdiv : q ∣ n/2 := (Nat.dvd_div_iff_mul_dvd he).mpr h2q
  have hcast : ((n/(2*q) : ℕ) : ℝ) = (odds n).card * (1 / (q:ℝ)) := by
    rw [odds_card he, ← Nat.div_div_eq_div_mul, Nat.cast_div hdiv
      (by exact_mod_cast (show q ≠ 0 by omega) : (q:ℝ) ≠ 0), div_eq_mul_one_div]
  rw [← hcast] at h
  exact ⟨Nat.cast_le.mp h.1, fun hb => (h.2 (Nat.cast_le.mpr hb)).trans (filter_subset ..)⟩

end CoprimeThirds
