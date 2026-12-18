module

public import UniformCount.FirstLevel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the height of the columns strictly to one side of a slope.
Then remove the excess height on the other side. Doing this from
both ends gives a first-level interval of width at least H - 1. -/

public section
namespace UniformCount.Planar
open Finset Width

variable {I : Type} [Fintype I] {w r : I → ℝ} {x y : I → ℤ}

theorem slope (hr : Fits w r) (hz : ∀ i, y i = 0 → r i = 0)
    (_hy : ∀ i, 0 ≤ y i) (hh : 1 < dot r y) (k : ℤ)
    (h : ∀ t, Layer w y t → dot t x < k + (∑ i, t i)) :
    (∑ i ∈ univ.filter (fun i => k*y i < x i), r i*(y i:ℝ)) ≤ 1 ∧
    ∃ t, Layer w y t ∧ dot r x - k*(dot r y-1) ≤ dot t x := by
  classical
  let a i := if k*y i < x i then r i else 0
  let b i := if k*y i < x i then 0 else r i
  have ha (i) : 0 ≤ a i ∧ a i ≤ r i := by unfold a; split <;> simp [(hr i).1]
  have hb (i) : 0 ≤ b i ∧ b i ≤ r i := by unfold b; split <;> simp [(hr i).1]
  have sum (v) : dot a v + dot b v = dot r v := by
    unfold dot; rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold a b; split <;> simp
  have small : dot a y ≤ 1 := by
    by_contra! ha'
    have hp := one_pos.trans ha'
    let t i := a i / dot a y
    have ht : Layer w y t := by
      refine ⟨fun i => ⟨div_nonneg (ha i).1 hp.le,
        (div_le_self (ha i).1 ha'.le).trans_lt ((ha i).2.trans_lt (hr i).2)⟩,?_,?_⟩
      · intro i hi; simp [t,a,hz _ hi]
      simp only [dot,t,div_mul_eq_mul_div,← sum_div]
      exact div_self hp.ne'
    apply (h t ht).not_ge
    calc
      _ = (k:ℝ)*dot t y + ∑ i, t i := by rw [ht.2.2,mul_one]
      _ ≤ dot t x := by
        unfold dot; rw [mul_sum,← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        by_cases hi : k*y i < x i
        · have hle : (k:ℝ)*y i+1 ≤ x i := by exact_mod_cast (show k*y i+1 ≤ x i by omega)
          nlinarith [mul_le_mul_of_nonneg_left hle (ht.1 i).1]
        simp [t,a,hi]
  refine ⟨by simpa [dot,a,ite_mul,sum_filter] using small,?_⟩
  have hp : 0 < dot b y := by linarith [sum y]
  let c := (dot r y-1)/dot b y
  have hc : 0 < c := div_pos (sub_pos.mpr hh) hp
  have hc' : c ≤ 1 := (div_le_one hp).mpr (by linarith [sum y])
  have eq : c*dot b y = dot r y-1 := div_mul_cancel₀ _ hp.ne'
  have bound : dot b x ≤ (k:ℝ)*dot b y := by
    unfold dot; rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : k*y i < x i
    · simp [b,hi]
    have hle : (x i:ℝ) ≤ k*(y i:ℝ) := by exact_mod_cast le_of_not_gt hi
    nlinarith [mul_le_mul_of_nonneg_left hle (hb i).1]
  let t i := r i-c*b i
  have he (v) : dot t v = dot r v-c*dot b v := by
    simp only [t,dot,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  refine ⟨t,⟨fun i => ⟨sub_nonneg.mpr ((mul_le_of_le_one_left (hb i).1 hc').trans (hb i).2),
    (sub_le_self _ (mul_nonneg hc.le (hb i).1)).trans_lt (hr i).2⟩,
    fun i hi => by simp [t,b,hz _ hi],by rw [he,eq]; ring⟩,?_⟩
  rw [he,← eq]; nlinarith [mul_le_mul_of_nonneg_left bound hc.le]

theorem spread (hr : Fits w r) (hz : ∀ i, y i = 0 → r i = 0)
    (hy : ∀ i, 0 ≤ y i) (hh : 1 < dot r y) (k : ℤ)
    (h : ∀ t, Layer w y t → (k:ℝ)+1-(∑ i, t i) < dot t x ∧ dot t x < k+(∑ i, t i)) :
    dot r y ≤ 2 ∧ ∃ s t, Layer w y s ∧ Layer w y t ∧ dot r y-1 ≤ dot t x-dot s x := by
  let v i := -x i
  have eq (t) : dot t v = -dot t x := by simp [v,dot,sum_neg_distrib]
  obtain ⟨h1,t,ht,ht'⟩ := slope hr hz hy hh k (fun a ha => (h a ha).2)
  obtain ⟨h2,s,hs,hs'⟩ := slope (x := v) hr hz hy hh (-k-1)
    (fun a ha => by rw [eq]; push_cast; linarith [(h a ha).1])
  rw [eq,eq] at hs'
  push_cast at hs'
  refine ⟨?_,s,t,hs,ht,by linarith⟩
  apply le_trans _ (show _ + _ ≤ (2:ℝ) from (add_le_add h1 h2).trans (by norm_num))
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hnon : 0 ≤ r i*(y i:ℝ) := mul_nonneg (hr i).1 (by exact_mod_cast hy i)
  by_cases hi : y i = 0
  · simp [hi]
  have hp := lt_of_le_of_ne (hy i) (Ne.symm hi)
  unfold v
  rw [sub_mul,neg_mul,one_mul]
  split_ifs <;> linarith

variable {G : Type} [AddCommGroup G] [Finite G]
  {m h : ℕ} {δ : ℝ} {χ : Point →+ G} {C : Finset G}

theorem Board.long (H : Board m h δ w x y χ C) (hy : ∀ i, 0 ≤ y i)
    (hu : 1 < U w x y) : False := by
  have hv := H.opposite hy hu
  obtain ⟨n,hc,hn⟩ := H.off
  have hn' : 0 < n := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hc
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  obtain ⟨u,hu',hz,_,he⟩ := level H.hw hy (j := 1) one_pos (by simpa using h1.trans_lt hn)
  obtain ⟨k,hk⟩ := H.gap_at_one hy hu hv (s := u) ⟨hu',hz,by simpa using he⟩
  let B := ∑ i ∈ above y, w i
  have ht := H.total
  rw [partition w x y] at ht
  have hm : (m:ℝ)+1-U w x y-V w x y < B := by
    unfold B; linarith [H.gap,H.zero,pos_mass H.hw x y,neg_mass H.hw x y]
  obtain ⟨d,hd,hd'⟩ := exists_between (max_lt hn hm)
  obtain ⟨hdn,hdm⟩ := max_lt_iff.mp hd
  have hd1 := h1.trans_lt hdn
  have hb := one_pos.trans (hd1.trans hd')
  let c := d/B
  have hp : 0 < c := div_pos (one_pos.trans hd1) hb
  have hp' : c < 1 := (div_lt_one hb).mpr hd'
  let r i := if y i = 0 then 0 else c*w i
  have hr : Fits w r := by
    intro i; unfold r; split
    · exact ⟨le_rfl,H.hw _⟩
    exact ⟨(mul_pos hp (H.hw i)).le,mul_lt_of_lt_one_left (H.hw _) hp'⟩
  have hd' : d ≤ dot r y := by
    calc
      _ = c*B := (div_mul_cancel₀ _ hb.ne').symm
      _ ≤ _ := by
        unfold B above; rw [sum_filter,mul_sum]
        refine sum_le_sum fun i _ => ?_
        by_cases hi : y i = 0
        · simp [hi]
        simp [r,hi]
        exact le_mul_of_one_le_right (mul_pos hp (H.hw i)).le
          (by exact_mod_cast (show 1 ≤ y i by have := hy i; omega))
  obtain ⟨hle,s,t,hs,ht,hwidth⟩ := spread hr (fun i hi => ite_eq_left hi) hy (hd1.trans_le hd') k hk
  have : n < 2 := by exact_mod_cast (show (n:ℝ) < 2 by linarith)
  rw [show n = 1 by omega,one_mul] at hc
  let l := dot s x-V w x y
  let b := dot t x+U w x y
  have hlen : l+(C.card:ℝ)+1 < b := by
    have hh : (C.card:ℝ)+1 ≤ m := by exact_mod_cast (Nat.le_mul_of_pos_right _ H.mult).trans_lt H.card
    unfold l b; linarith
  apply hc.not_ge
  apply run_bound _ (χ (0,1)) C hlen
  intro i hi hi'
  let a := max (dot s x) (min (dot t x) (i:ℝ))
  have hst : dot s x ≤ dot t x := by linarith
  have ha : a ≤ dot t x := max_le hst (min_le_left ..)
  obtain ⟨v,hv',hx⟩ := interpolate hs ht (le_max_left _ _) ha
  have hl : dot v x-V w x y < i := by
    rw [hx,sub_lt_iff_lt_add]
    exact max_lt (sub_lt_iff_lt_add.mp hi) ((min_le_right ..).trans_lt (by linarith))
  have hr : (i:ℝ) < dot v x+U w x y := by
    rw [hx,← sub_lt_iff_lt_add]
    exact lt_of_lt_of_le (lt_min (by unfold b at hi'; linarith) (by linarith)) (le_max_right ..)
  obtain ⟨a,hf,_,_,he,he'⟩ := fill H.hw (one_pos.trans hu) (one_pos.trans hv).le v hv'.1 hl hr hv'.2.1
  have co := H.colors (i,1) (half_open hf ⟨he,by simpa using he'.trans hv'.2.2⟩
    (H.has_above hy) (.inl one_pos) (has_pos (one_pos.trans hu)) (has_neg (one_pos.trans hv)))
  rw [coordinates,one_zsmul] at co; exact co

end UniformCount.Planar
