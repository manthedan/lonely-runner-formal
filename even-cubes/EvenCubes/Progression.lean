module

public import EvenCubes.Rate

/-! # Counting in one odd progression (§2) -/

@[expose] public section
namespace EvenCubes.Screen
open Finset

variable {a c M k b n L t : ℕ} {T A : Finset ℕ} {κ : ℝ}

private theorem interval_count [NeZero M] [NeZero k] (hc : M.Coprime k)
    (ha : a ≤ c) (r : ZMod k) (E : Finset (ZMod M))
    (ht : ∀ m ∈ T, m ∈ Ico a c ∧ (m : ZMod M) ∈ E ∧ (m : ZMod k) = r) :
    M*k * #T ≤ (c-a) * #E + M*k * (2*M) := by
  have hsub : T ∪ refinedPrefix E r a ⊆ refinedPrefix E r c := by
    intro m hm
    rcases mem_union.mp hm with h|h
    · obtain ⟨h,he,hr⟩ := ht m h
      exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp h).2,he,hr⟩
    exact filter_subset_filter _ (range_mono ha) h
  have hdis : Disjoint T (refinedPrefix E r a) := by
    refine disjoint_left.mpr fun m h h' => ?_
    exact (mem_range.mp (mem_filter.mp h').1).not_ge (mem_Ico.mp (ht m h).1).1
  have h := Nat.mul_le_mul_left (M*k) (card_le_card hsub)
  rw [card_union_of_disjoint hdis,mul_add] at h
  have hlo := (crt_prefix_bound hc E r a).1
  have hhi := (crt_prefix_bound hc E r c).2
  rw [hc.lcm_eq_mul,mul_add] at hlo
  rw [hc.lcm_eq_mul] at hhi
  have he : #(compatibleRows E 1 r) ≤ #E := card_filter_le ..
  have eq := congrArg (· * #(compatibleRows E 1 r)) (Nat.sub_add_cancel ha)
  rw [add_mul] at eq
  have := Nat.mul_le_mul_left (c-a) he
  rw [show M*k*(2*M) = M*k*M + M*k*M by ring]
  omega

private theorem progression [NeZero M] (hb : Odd b) (hc : M.Coprime (2*b))
    (ha : a ≤ c) (i : ZMod b) (E : Finset (ZMod M)) (he : (#E : ℝ) ≤ rate b * M)
    (ht : ∀ m ∈ T, m ∈ Ico a c ∧ (m : ZMod M) ∈ E ∧ Odd m ∧ (m : ZMod b) = i) :
    (#T : ℝ) ≤ rate b * ((c:ℝ)-a) / (2*b) + 2*M := by
  have hb' := hb.pos
  have hca : (0:ℝ) ≤ (c:ℝ)-a := sub_nonneg.mpr (Nat.cast_le.mpr ha)
  have hrate : 0 ≤ rate b := by unfold rate; split <;> norm_num
  rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp only [card_empty,Nat.cast_zero]; positivity
  have : NeZero (2*b) := ⟨by positivity⟩
  have h := interval_count hc ha (x : ZMod (2*b)) E (T:=T) (by
    intro y hy
    obtain ⟨hy,he,ho,hi⟩ := ht y hy
    obtain ⟨_,_,ho',hi'⟩ := ht x hx
    refine ⟨hy,he,?_⟩
    have hm : y ≡ x [MOD 2] := (Nat.odd_iff.mp ho).trans (Nat.odd_iff.mp ho').symm
    have hm' := (ZMod.natCast_eq_natCast_iff ..).mp (hi.trans hi'.symm)
    rw [ZMod.natCast_eq_natCast_iff, ← (Nat.coprime_two_left.mpr hb).lcm_eq_mul]
    exact Nat.mod_lcm hm hm')
  have hr := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast [Nat.cast_sub ha] at hr
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ)*(2*b) by positivity)
  rw [mul_add, mul_assoc _ _ (rate b * _ / _), mul_div_cancel₀ _ (by positivity : (2:ℝ)*b ≠ 0)]
  linarith only [hr,mul_le_mul_of_nonneg_left he hca]

/-- Count the good totals in the chosen direction, including the
incomplete periods at both ends of the interval. -/
theorem oriented (hκ : 0 < κ) (hL : 1 ≤ κ*L) (hb : Odd b)
    (hbud : ((period L b:ℝ)+6)*period L b ≤ κ*t)
    (ha : a ≤ c) (i : ZMod b) (hi : IsUnit i)
    (ht : ∀ m ∈ T, m ∈ Ico a c ∧ Ready n L t A κ m ∧ Odd m ∧ (m : ZMod b) = i) :
    (#T : ℝ) ≤ rate b * ((c:ℝ)-a) / (2*b) + 2*period L b := by
  let M := period L b
  let X := eligibleClasses M ∩ T.image (Nat.cast : ℕ → ZMod M)
  have hh : X ⊆ eligibleClasses M := inter_subset_left
  have hp := population (A:=A) (n:=n) hL hκ (show M = period L b from rfl) hbud X hh (by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    obtain ⟨_,h,ho,he⟩ := ht m hm
    exact ⟨m,rfl,h,ho,(ZMod.isUnit_iff_coprime ..).mp (he.symm ▸ hi)⟩)
  apply progression hb (cop L b) ha i _ (allowed_rate hh hp (cop L b))
  intro m hm
  obtain ⟨h,_,ho,he⟩ := ht m hm
  exact ⟨h,mem_compl.mpr fun hx => (mem_sdiff.mp hx).2
    (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,mem_image_of_mem _ hm⟩),ho,he⟩

end EvenCubes.Screen
