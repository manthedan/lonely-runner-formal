module

public import CoprimeThirds.Weight

/-! # A lower bound for the small values of reciprocal load

Condition on a miss at the least remaining test. For a small threshold,
continue inductively with the other tests. For a larger threshold, the
conditional first moment suffices.
-/

@[expose] public section

namespace CoprimeThirds
open Finset

private lemma tail_scalar {q t : ℝ} (hq : 3 ≤ q) (ht : 1/(q+1) ≤ t)
    (ht' : t ≤ 1/(q-1)) :
    (q-1)*t/2 ≤ (1-1/q)*(1 - 1/(2*(q+1))/t) := by
  have hp : 0 < q := by linarith
  have hm : 0 < q-1 := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hnl : 0 ≤ ((q+1)*t-1)*(1-(q-1)*t) :=
    mul_nonneg (sub_nonneg.mpr (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp ht))
      (sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hm).mp ht'))
  have hsq : (q+1)*q*t^2 - 2*(q+1)*t + 1 ≤ 0 := by
    have hrel : (q+1)*t ≤ 2 := by
      apply le_of_mul_le_mul_right _ hm
      have he := (le_div_iff₀ hm).mp ht'
      nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ q+1)]
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr hrel)]
  field_simp
  linarith only [hsq]

variable {α : Type} [DecidableEq α] {P : Finset ℕ} {U : Finset α}
  {E : ℕ → Finset α} {q : ℕ}

private lemma low_markov (h : Trials P U E) {t v : ℝ} (ht : 0 < t)
    (hv : (∑ p ∈ P, (1 / (p:ℝ))^2) ≤ v) :
    U.card * (1 - v/t) ≤ ((U.filter fun x => load P E x < t).card : ℝ) := by
  let L := U.filter fun x => load P E x < t
  have hc : ((U \ L).card : ℝ) + L.card = U.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show L ⊆ U from filter_subset ..)
  have hu := h.markov (U \ L) sdiff_subset (t := t) (by
    intro x hx
    obtain ⟨hxU,hxL⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun hlt => hxL (mem_filter.mpr ⟨hxU,hlt⟩))
  have hu' := hu.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hn := (le_div_iff₀ ht).mpr hu'
  rw [mul_sub,mul_one,← mul_div_assoc]
  change (U.card : ℝ) - _ ≤ L.card
  linarith only [hn,hc]

private lemma tail_induction (h : Trials P U E) (hq : 3 ≤ q) (ho : Odd q)
    (hP : ∀ p ∈ P, Odd p ∧ q ≤ p) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/((q:ℝ)-1)) :
    U.card * (((q:ℝ)-1)*t/2) ≤ ((U.filter fun x => load P E x < t).card : ℝ) := by
  induction P using Finset.strongInductionOn generalizing q U t with
  | _ P ih =>
    have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq
    have hqt : ((q:ℝ)-1)*t ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ (by linarith)).mp hu
    obtain h0 | hne := P.eq_empty_or_nonempty
    · subst P
      simp only [load,sum_empty,ht,filter_true]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    let p := P.min' hne
    have hp : p ∈ P := min'_mem _ hne
    obtain ⟨hop,hqp⟩ := hP p hp
    have hr : (q:ℝ) ≤ p := by exact_mod_cast hqp
    have hpr := hqr.trans hr
    have hpp : (0:ℝ) < p := by linarith
    have hpm : (0:ℝ) < p-1 := by linarith
    have hrest : ∀ r ∈ P.erase p, Odd r ∧ p+2 ≤ r := by
      intro r hr
      obtain ⟨hne',hr'⟩ := mem_erase.mp hr
      have hle : p ≤ r := min'_le P r hr'
      have hor := (hP r hr').1
      refine ⟨hor,?_⟩
      rw [Nat.odd_iff] at hop hor
      omega
    let u := min t (1 / ((p:ℝ)-1))
    have hu0 : 0 < u := by unfold u; positivity
    have hu1 : u ≤ 1 / ((p:ℝ)-1) := min_le_right ..
    have hcomp : ((q:ℝ)-1)*t/2 ≤ ((p:ℝ)-1)*u/2 := by
      unfold u
      rcases le_total t (1/((p:ℝ)-1)) with hle | hle
      · rw [min_eq_left hle]
        gcongr
      · rw [min_eq_right hle,mul_one_div,div_self hpm.ne']
        linarith
    have hsub : ((U \ E p).filter fun x => load (P.erase p) E x < u) ⊆
        U.filter fun x => load P E x < t := by
      intro x hx
      obtain ⟨hxm,hl⟩ := mem_filter.mp hx
      obtain ⟨hxU,hxp⟩ := mem_sdiff.mp hxm
      refine mem_filter.mpr ⟨hxU,?_⟩
      rw [load_erase hp,ite_eq_right hxp,zero_add]
      exact hl.trans_le (min_le_left ..)
    refine (mul_le_mul_of_nonneg_left hcomp (by positivity : (0:ℝ) ≤ U.card)).trans
      (le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub)))
    have h3 : 3 ≤ p+2 := by omega
    have hodd : Odd (p+2) := hop.add_even (by decide)
    have he : ((p+2:ℕ):ℝ)-1 = (p:ℝ)+1 := by push_cast; ring
    rcases le_total u (1/((p:ℝ)+1)) with hsmall | hlarge
    · have hi := ih _ (erase_ssubset hp) (h.miss hp) h3 hodd hrest hu0 (he.symm ▸ hsmall)
      rw [h.card_miss hp,he] at hi
      refine le_trans ?_ hi
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      linarith
    · have hv := variance_le h3 hodd hrest
      rw [he] at hv
      refine le_trans ?_ (low_markov (h.miss hp) hu0 hv)
      rw [h.card_miss hp,mul_assoc]
      exact mul_le_mul_of_nonneg_left (tail_scalar hpr hlarge hu1) (by positivity)

/-- Even after excluding the smallest test, the load is below any
threshold up to the first reciprocal on a linearly large fraction. -/
lemma Trials.lower_tail (h : Trials P U E) (hq : 3 ≤ q) (ho : Odd q)
    (hP : ∀ p ∈ P, Odd p ∧ q ≤ p) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/(q:ℝ)) :
    U.card * (((q:ℝ)-1)*t/2) ≤ ((U.filter fun x => load P E x < t).card : ℝ) := by
  have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq
  exact tail_induction h hq ho hP ht
    (hu.trans (one_div_le_one_div_of_le (by linarith) (by linarith)))

end CoprimeThirds
