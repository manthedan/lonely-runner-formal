module

public import UniformCount.EightDirections
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Three coplanar vertices. In suitable order the middle ray is the sum
of an outer column and a step on the other outer ray. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

def Coords (y : I → XYZ) (i j k : I) (a b : ℝ) :=
  ∀ l, (y k l:ℝ) = a*y i l+b*y j l

theorem resolve_two {a b c : XYZ} (hn : ¬Parallel a b) (hc : triple a b c = 0) :
    ∃ r s : ℝ, ∀ l, (c l:ℝ) = r*a l+s*b l := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp (normal_ne hn)
  let d : XYZ := Pi.single l 1
  have hd : triple a b d ≠ 0 := by
    simpa [triple,d,Pi.single_apply,mul_ite] using (show normal a b l ≠ 0 from hl)
  obtain ⟨r,s,t,he⟩ := resolve_three hd c
  have ht : t = 0 := by
    have hsum := congrArg (Int.cast (R := ℝ)) hc
    simp only [triple,Int.cast_sum,Int.cast_mul,Int.cast_zero,he,mul_add,sum_add_distrib] at hsum
    have zero (x : XYZ) (hx : triple a b x = 0) (u : ℝ) :
        ∑ k, (normal a b k:ℝ)*(u*x k) = 0 := by
      simp_rw [mul_left_comm _ u,← mul_sum]
      rw [show ∑ k, (normal a b k:ℝ)*x k = 0 by unfold triple at hx; exact_mod_cast hx,mul_zero]
    rw [zero a (by rw [triple_formula]; ring) r,zero b (by rw [triple_formula]; ring) s,
      zero_add,zero_add] at hsum
    simp_rw [mul_left_comm _ t,← mul_sum] at hsum
    apply (mul_eq_zero.mp hsum).resolve_right
    unfold triple at hd; exact_mod_cast hd
  exact ⟨r,s,fun m => by simpa [ht] using he m⟩

noncomputable def tri [DecidableEq I] {G : Type} [AddCommGroup G] (i j k : I) (a b c : G) :=
  (Pi.single i a + Pi.single j b + Pi.single k c : I → G)

section
variable [DecidableEq I]

theorem tri_total (i j k : I) (a b c : ℝ) : ∑ m, tri i j k a b c m = a+b+c := by
  simp [tri,Pi.single_apply,sum_add_distrib]

theorem tri_sum (i j k : I) (a b c : ℝ) (f : I → ℝ) :
    ∑ m, tri i j k a b c m*f m = a*f i+b*f j+c*f k := by
  simp [tri,Pi.single_apply,add_mul,ite_mul,sum_add_distrib]

theorem tri_eval (i j k : I) (a b c : ℤ) (l) :
    (eval y (tri i j k a b c) l : ℝ) = a*(y i l:ℝ)+b*y j l+c*y k l := by
  simp [tri,eval_apply,Pi.single_apply,add_mul,ite_mul,sum_add_distrib]

omit [Fintype I] in
theorem tri_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (m : I) :
    0 ≤ tri i j k a b c m := by
  simp only [tri,Pi.add_apply,Pi.single_apply]
  split_ifs <;> positivity

theorem Coords.available {a b r s : ℝ} (h : Coords y i j k a b)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s) (u v w : ℤ)
    (hx : ∀ l, (eval y (tri i j k u v w) l:ℝ) = r*y i l+s*y j l) :
    Available y (eval y (tri i j k u v w)) := by
  obtain ⟨d,hd,hl⟩ := exists_between (lt_min (div_pos hr ha) (div_pos hs hb))
  have h1 := sub_pos.mpr ((lt_div_iff₀ ha).mp (lt_min_iff.mp hl).1)
  have h2 := sub_pos.mpr ((lt_div_iff₀ hb).mp (lt_min_iff.mp hl).2)
  refine ⟨_,tri i j k (r-d*a) (s-d*b) d,rfl,fun m =>
    ⟨tri_nonneg h1.le h2.le hd.le _,?_⟩,fun l => ?_⟩
  · simp only [tri,Pi.add_apply,Pi.single_apply]
    intro he; split_ifs at he ⊢ <;> first | (exfalso; linarith) | simp
  rw [tri_sum,hx,h l]; ring

end

theorem Vertex.test_triangle [DecidableEq I] (hv : Vertex y) (hi : Function.Injective y) (hnz : ∀ i, y i ≠ 0)
    (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j)
    {a b r s t : ℝ} (h : Coords y i j k a b) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hl : r+s+t ≤ 1)
    (hp : 0 < r+t*a) (hq : 0 < s+t*b)
    (u v w : ℤ) (hx : ∀ l, (eval y (tri i j k u v w) l:ℝ) = (r+t*a)*y i l+(s+t*b)*y j l) :
    t = 1 := by
  have eq := hv _ (h.available ha hb hp hq u v w hx) (tri i j k r s t)
    (tri_nonneg hr hs ht) (by rw [tri_total]; exact hl) (fun l => by rw [tri_sum,hx,h l]; ring)
  have e (l) : (eval y (tri i j k u v w) l:ℝ) = (r+s+t)*(eval y (tri i j k u v w) l:ℝ) := by
    have each (m) (_ : m ∈ univ) : tri i j k r s t m*y m l =
        tri i j k r s t m*(eval y (tri i j k u v w) l:ℝ) := by
      rcases (tri_nonneg (i := i) (j := j) (k := k) hr hs ht m).eq_or_lt with he|he
      · rw [← he,zero_mul,zero_mul]
      rw [eq m he]
    have := sum_congr rfl each
    rw [← sum_mul,tri_total,tri_sum,h l] at this
    rw [hx] at this ⊢
    linarith
  have ht' : 0 < t := by
    by_contra! he
    have : t = 0 := by linarith
    rw [this,zero_mul,add_zero] at hp hq
    exact hij (hi ((eq i (by simp [tri,hij,hik,hp])).trans
      (eq j (by simp [tri,hij.symm,hjk,hq])).symm))
  have ek := eq k (by simp [tri,hik.symm,hjk.symm,ht'])
  have er : r = 0 := le_antisymm (le_of_not_gt fun hr' => hik (hi
    ((eq i (by simp [tri,hij,hik,hr'])).trans ek.symm))) hr
  have es : s = 0 := le_antisymm (le_of_not_gt fun hs' => hjk (hi
    ((eq j (by simp [tri,hij.symm,hjk,hs'])).trans ek.symm))) hs
  by_contra hn
  apply hnz k
  funext l
  have he := e l
  rw [← ek,er,es] at he
  change y k l = 0
  exact_mod_cast (mul_eq_zero.mp (show (1-t)*(y k l:ℝ) = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr (Ne.symm hn))

theorem Vertex.triangle_order (hv : Vertex y) (hi : Function.Injective y) (hn : ∀ i, y i ≠ 0)
    (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j)
    {a b : ℝ} (h : Coords y i j k a b) (hb : 0 < b) (hle : b ≤ a) :
    a = 1 := by
  classical
  have ha := hb.trans_le hle
  have test := @Vertex.test_triangle _ _ y i j k _ hv hi hn hik hjk hij
  rcases lt_trichotomy a 1 with hl|hl|hl
  · have big : 1 < a+b := by
      by_contra! le
      have hv' := hv _ (available_self y k) (tri i j k a b 0)
        (tri_nonneg ha.le hb.le le_rfl) (by rw [tri_total]; linarith)
        (by intro l; rw [tri_sum,h l]; ring)
      exact hik (hi (hv' i (by simp [tri,hij,ha])))
    have e := test h ha hb (sub_nonneg.mpr hl.le) (sub_nonneg.mpr (hle.trans hl.le))
      (le_refl 0) (by linarith) (by linarith) (by linarith) 1 1 (-1) (fun l => by
        rw [tri_eval,h l]; push_cast; ring)
    norm_num at e
  · exact hl
  by_cases hh : b < 1
  · have e := test h ha hb (le_refl 0) (div_pos hb ha).le
      (show 0 ≤ 1-1/a by rw [sub_nonneg,div_le_iff₀ ha]; linarith)
      (by field_simp; linarith) (by field_simp; linarith) (by field_simp; nlinarith)
      (-1) 0 1 (fun l => by rw [tri_eval,h l]; push_cast; field_simp; ring)
    field_simp at e
    linarith
  have e := test h ha hb (le_refl 0) (show 0 ≤ 1-b/a by rw [sub_nonneg,div_le_iff₀ ha]; linarith)
    (div_pos one_pos ha).le (by field_simp; linarith) (by field_simp; linarith)
    (by field_simp; linarith) 1 1 0 (fun l => by rw [tri_eval]; push_cast; field_simp; ring)
  field_simp at e
  linarith

def Diagonal (y : I → XYZ) (i j k : I) (r : ℝ) :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 0 < r ∧ r ≤ 1 ∧ Coords y i j k r 1

theorem Vertex.triangle (hv : Vertex y) (hi : Function.Injective y) (hn : ∀ i, y i ≠ 0)
    {S : Finset I} (hs : S.card = 3) (flat : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, triple (y i) (y j) (y k) = 0) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, ∃ r, Diagonal y i j k r := by
  classical
  have good (i j k) (hi' : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : Coords y i j k a b) :
      ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, ∃ r, Diagonal y i j k r := by
    have h' : Coords y j i k b a := fun l => by rw [h l,add_comm]
    rcases le_total a b with hl|hl
    · have := hv.triangle_order hi hn hjk hik hij.symm h' ha hl
      subst b
      exact ⟨_,hi',_,hj,_,hk,a,hij,hik,hjk,ha,hl,h⟩
    have := hv.triangle_order hi hn hik hjk hij h hb hl
    subst a
    exact ⟨_,hj,_,hi',_,hk,b,hij.symm,hjk,hik,hb,hl,h'⟩
  obtain ⟨i,j,k,hij,hik,hjk,he⟩ := card_eq_three.mp hs
  have h1 : i ∈ S := by simp [he]
  have h2 : j ∈ S := by simp [he]
  have h3 : k ∈ S := by simp [he]
  have ap := hv.apart hn hi
  obtain ⟨a,b,h⟩ := resolve_two (ap i j hij) (flat i h1 j h2 k h3)
  have na : a ≠ 0 := fun e => ap j k hjk (parallel_of_scale (r := b) (by simpa [e] using h))
  have nb : b ≠ 0 := fun e => ap i k hik (parallel_of_scale (r := a) (by simpa [e] using h))
  rcases lt_or_gt_of_ne na with ha|ha <;> rcases lt_or_gt_of_ne nb with hb|hb
  · let d := 1/(1-a-b)
    have hd : 0 < d := div_pos one_pos (by linarith)
    have e := hv 0 (available_zero _) (tri i j k (d*(-a)) (d*(-b)) d)
      (tri_nonneg (mul_nonneg hd.le (neg_nonneg.mpr ha.le)) (mul_nonneg hd.le (neg_nonneg.mpr hb.le)) hd.le)
      (by rw [tri_total]; linarith [show d*(1-a-b) = 1 by exact div_mul_cancel₀ _ (by linarith)])
      (fun l => by rw [tri_sum,h]; simp; ring)
    exact (hn k (e k (by simp [tri,hik.symm,hjk.symm,hd]))).elim
  · exact good k i j h3 h1 h2 hik.symm hjk.symm hij (1/b) (-a/b) (by positivity)
      (div_pos (neg_pos.mpr ha) hb) (fun l => by rw [h]; field_simp; ring)
  · exact good k j i h3 h2 h1 hjk.symm hik.symm hij.symm (1/a) (-b/a) (by positivity)
      (div_pos (neg_pos.mpr hb) ha) (fun l => by rw [h]; field_simp; ring)
  exact good i j k h1 h2 h3 hij hik hjk a b ha hb h

end UniformCount.Columns
