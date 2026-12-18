module

public import UniformCount.PlanarBoard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The short half-plane. Replace positive horizontal columns by
primitive steps at their full reach. Any lattice hit in this smaller
list has positive height. Parity bounds the total by three and the
degree-zero moment forces at least one full fiber. -/

public section
namespace UniformCount.Planar
open Finset Width

variable {I G : Type} [Fintype I] [AddCommGroup G]
  {m h : ℕ} {δ : ℝ} {w : I → ℝ} {x y : I → ℤ} {χ : Point →+ G} {C : Finset G}

theorem lift_counts (hw : ∀ i, 0 < w i) (S : Finset I) (a : S → ℝ) (ha : ∀ i, 1 ≤ a i)
    (t : S → ℝ) (ht : Fits (fun i : S => w i*a i) t) (hp : 0 < ∑ i, t i) :
    ∃ u, Fits w u ∧ (∑ i, u i) ≤ ∑ i, t i ∧ (∃ i ∈ S, 0 < u i) ∧
      (∀ i ∉ S, u i = 0) ∧
      ∀ (v : I → ℤ) (b : S → ℤ), (∀ i : S, (v i:ℝ) = a i * b i) → dot u v = dot t b := by
  classical
  let u (i : I) := if hi : i ∈ S then t ⟨i,hi⟩ / a ⟨i,hi⟩ else 0
  have he (i : S) : u i = t i/a i := by simp [u]
  have out (i) (hi : i ∉ S) : u i = 0 := by simp [u,hi]
  have hpos (i) := one_pos.trans_le (ha i)
  refine ⟨u,fun i => ?_,?_,?_,out,?_⟩
  · by_cases hi : i ∈ S
    · let j : S := ⟨i,hi⟩
      rw [show u i = t j/a j from he j]
      exact ⟨div_nonneg (ht j).1 (hpos j).le,(div_lt_iff₀ (hpos j)).mpr (ht j).2⟩
    exact (out i hi).symm ▸ ⟨le_rfl,hw i⟩
  · rw [← sum_subset (subset_univ S) (fun i _ => out i),← sum_coe_sort]
    exact sum_le_sum fun i _ => (he i).le.trans (div_le_self (ht i).1 (ha i))
  · obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    exact ⟨i,i.property,(he i).symm ▸ div_pos (lt_of_le_of_ne (ht i).1 hi.symm) (hpos _)⟩
  intro v b hb
  unfold dot
  rw [← sum_subset (subset_univ S) (fun i _ hi => by rw [out _ hi,zero_mul]),← sum_coe_sort]
  exact sum_congr rfl fun i _ => by rw [he,hb,← mul_assoc,div_mul_cancel₀ _ (hpos i).ne']

theorem neg_ray {t : I → ℝ} (ht : Fits w t) (hy : ∀ i, 0 ≤ y i)
    (hz : dot t y = 0) (hneg : dot t x < 0) : -dot t x < V w x y := by
  let v i := -x i
  have he : U w v y = V w x y := by simp [U,V,pos,neg,v]
  have hx : dot t v = -dot t x := by simp [dot,v,sum_neg_distrib]
  have hp : 0 < U w v y := by
    by_contra! hu
    have hw i := (ht i).1.trans_lt (ht i).2
    have hh := (pos_mass hw v y).trans hu
    apply hneg.not_ge
    refine sum_nonneg fun j _ => ?_
    by_cases hj : t j = 0
    · simp [hj]
    have hyj := height_zero (fun i => (ht i).1) hy hz j hj
    apply mul_nonneg (ht j).1
    by_contra! hj'
    have hin : j ∈ pos v y := mem_filter.mpr ⟨mem_univ _,hyj,by
      exact neg_pos.mpr (by exact_mod_cast hj')⟩
    exact hh.not_gt (sum_pos (fun i _ => hw i) ⟨j,hin⟩)
  rw [← he,← hx]; exact ray_limit ht hy hz hp

theorem Board.short (H : Board m h δ w x y χ C) (hy : ∀ i, 0 ≤ y i)
    (hv : 0 < V w x y) (hle : V w x y ≤ U w x y) (hu : U w x y ≤ 1) : False := by
  classical
  let S := univ.filter fun i => y i ≠ 0 ∨ 0 < x i
  let a (i : S) := if y i = 0 then (x i:ℝ) else 1
  let b (i : S) := if y i = 0 then 1 else x i
  let d (i : S) := y i
  let r (i : S) := w i*a i
  have ha (i) : 1 ≤ a i := by
    unfold a; split
    next e => exact_mod_cast (show 1 ≤ x i from (mem_filter.mp i.property).2.resolve_left (not_not.mpr e))
    exact le_rfl
  have hr (i) : 0 < r i := mul_pos (H.hw _) (one_pos.trans_le (ha i))
  have he : (∑ i, r i) = (∑ i ∈ above y, w i) + U w x y := by
    change (∑ i : S, w i * (if y i = 0 then (x i:ℝ) else 1)) = _
    rw [sum_coe_sort S (fun i => w i * (if y i = 0 then (x i:ℝ) else 1))]
    simp only [S,above,U,pos,sum_filter,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp_all
  have pull (t : S → ℝ) (p : Point) (hp : 0 < ∑ i, t i) (ht : Fits r t)
      (hs : Site b d t p) : Open w x y p ∧ ¬(∑ i, t i) ≤ 1 := by
    obtain ⟨u,hf,hc,⟨j,hj,hj'⟩,hout,hval⟩ := lift_counts H.hw S a ha t ht hp
    have hs' : Site x y u p := ⟨(hval x b (by
      intro i; by_cases e : y i = 0 <;> simp [a,b,e])).trans hs.1,
      (hval y d (by intro i; by_cases e : y i = 0 <;> simp [a,d,e])).trans hs.2⟩
    have hpos : 0 < p.2 := by
      by_contra! hz
      have h0 : dot u y = 0 := by
        rw [hs'.2,le_antisymm hz (height_nonneg (fun i => (hf i).1) hy hs'),Int.cast_zero]
      have on := height_zero (fun i => (hf i).1) hy h0
      have hx (i) (hi : u i ≠ 0) : 0 < x i :=
        (mem_filter.mp (show i ∈ S from of_not_not fun h => hi (hout _ h))).2.resolve_left
          (not_not.mpr (on i hi))
      have hplus : 0 < dot u x := by
        apply sum_pos'
        · intro i _
          by_cases hi : u i = 0
          · simp [hi]
          exact mul_nonneg (hf i).1 (by exact_mod_cast (hx _ hi).le)
        exact ⟨j,mem_univ _,mul_pos hj' (by exact_mod_cast hx j hj'.ne')⟩
      have hlt := (ray_limit hf hy h0 (hv.trans_le hle)).trans_le hu
      rw [hs'.1] at hplus hlt
      have : 0 < p.1 := by exact_mod_cast hplus
      have : p.1 < 1 := by exact_mod_cast hlt
      omega
    have ho := half_open hf hs' (H.has_above hy) (.inl hpos) (has_pos (hv.trans_le hle)) (has_neg hv)
    exact ⟨ho,fun h => H.cost u p ⟨hf,hc.trans h,hs'⟩ ho⟩
  have small : ∑ i, r i ≤ 3 := by
    by_contra! hm
    obtain ⟨t,p,hp,hf,hc,hs⟩ := planar_cheap r b d hr hm
    exact (pull t p hp hf hs).2 hc
  have mm : (2:ℝ) ≤ m := by exact_mod_cast H.marks
  have ht := H.total
  rw [partition w x y] at ht
  have hp := pos_mass H.hw x y
  have hn := neg_mass H.hw x y
  have mlt : (m:ℝ) < 3 := by linarith [H.zero,H.gap]
  have hm : m = 2 := by
    have : m < 3 := by exact_mod_cast mlt
    have := H.marks; omega
  have big : 2 < ∑ i, r i := by linarith [H.zero,H.gap]
  obtain ⟨t,p,ht',hf,hs⟩ := planar_hit r b d hr big
  have hcard := card_pos.mpr (show C.Nonempty from ⟨_,H.colors p (pull t p ht' hf hs).1⟩)
  have hh := (Nat.le_mul_of_pos_left h hcard).trans_lt H.card
  have hk := H.mult
  have endpt := H.packets (by omega) _ (hv.trans_le hle) le_rfl hle
  have bound : (∑ i ∈ pos x y, w i)+(∑ i ∈ neg x y, w i)-U w x y ≤
      (∑ i ∈ pos x y, w i)*(∑ i ∈ neg x y, w i)/U w x y :=
    (le_div_iff₀ (hv.trans_le hle)).mpr (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (hn.trans hle))])
  linarith

end UniformCount.Planar
