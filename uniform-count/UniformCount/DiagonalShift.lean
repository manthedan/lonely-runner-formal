module

public import UniformCount.SevenSteps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A primitive step on a diagonal can be added to residual witnesses.
Remove enough weight to prevent any witness in the plane of the triple. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

variable {r s : ℝ} {w t : I → ℝ} {a z : I → ℤ} {q : ℕ} {c : I → ZMod q}
  {A : Finset (ZMod q)}

theorem Trapped.interior (h : Trapped y w c A) (ht : ∀ i, 0 ≤ t i ∧ t i < w i)
    (hi : InteriorCounts y t) (hp : 0 < ∑ i, t i)
    (he : ∀ l, ∑ i, t i*y i l = (eval y z l:ℝ)) : eval c z ∈ A := by
  obtain ⟨f,hf,hf'⟩ := hi
  let N := 1+∑ i, |f i/t i|
  have hn : 0 < N := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
  have pos (i) : 0 < t i + f i / N := by
    by_cases hz : t i = 0
    · rw [hz,zero_add]; exact div_pos (hf i hz) hn
    have hx := lt_of_le_of_ne (ht i).1 (Ne.symm hz)
    have hl : -(f i/t i) < N := (neg_le_abs _).trans_lt
      ((single_le_sum (fun j _ => abs_nonneg (f j/t j)) (mem_univ i)).trans_lt
        (lt_add_of_pos_left _ one_pos))
    rw [← neg_div,div_lt_iff₀ hx] at hl
    rw [← neg_lt_iff_pos_add,← neg_div,div_lt_iff₀ hn]; linarith
  obtain ⟨u,hu,_,hm⟩ := mix_counts ht (fun i => (pos i).le) one_pos
  have pu (i) : 0 < u i :=
    (hu i).1.lt_of_ne fun e => (pos i).ne' ((hu i).2.2 e.symm).1
  obtain ⟨j,hj,_⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  refine h u z ⟨fun i => ⟨(pu i).le,fun _ => (hu i).2.1,fun e => ((pu i).ne' e).elim⟩,
    sum_pos (fun i _ => pu i) ⟨_,hj⟩,fun l => ?_⟩
  apply Eq.trans _ (he l)
  exact hm _ (by simp only [add_mul,sum_add_distrib,div_mul_eq_mul_div,← sum_div,hf',zero_div,add_zero])

theorem two_unique {a b : XYZ} (hn : ¬Parallel a b) {u v x y : ℝ}
    (h : ∀ l, u*a l+v*b l = x*a l+y*b l) : u = x ∧ v = y := by
  unfold Parallel at hn
  push Not at hn
  obtain ⟨k,l,hkl⟩ := hn
  have ne : (a k:ℝ)*b l-a l*b k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkl)
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u-x)*((a k:ℝ)*b l-a l*b k) = 0 by
      linear_combination (b l:ℝ)*h k-(b k:ℝ)*h l)).resolve_right ne
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (v-y)*((a k:ℝ)*b l-a l*b k) = 0 by
    linear_combination (a k:ℝ)*h l-(a l:ℝ)*h k)).resolve_right ne

theorem Diagonal.outside (hd : Diagonal y i j k r) (ap : Apart y)
    (hv : Vertex y) (hn : ∀ l, y l ≠ 0)
    (hw : ∀ l, 0 < w l ∧ w l < 1) (hjk : w j+w k ≤ 1)
    (ht : Witness y w t z) : ∃ l, 0 < t l ∧ triple (y i) (y j) (y l) ≠ 0 := by
  classical
  obtain ⟨hij,hik,hjk',hr,_,he⟩ := hd
  by_contra! hf
  let S := univ.filter fun l => triple (y i) (y j) (y l) = 0
  have hs : S = {i,j,k} := by
    have cap := hv.plane_set ap hn hij S (fun l hl => (mem_filter.mp hl).2)
    have h1 : triple (y i) (y j) (y i) = 0 := by rw [triple_formula]; ring
    have h2 : triple (y i) (y j) (y j) = 0 := by rw [triple_formula]; ring
    have h3 : triple (y i) (y j) (y k) = 0 := by
      have e (a) (h : triple (y i) (y j) a = 0) (s : ℝ) :
          ∑ l, (normal (y i) (y j) l:ℝ)*(s*a l) = 0 := by
        simp_rw [mul_left_comm _ s,← mul_sum]
        rw [show ∑ l, (normal (y i) (y j) l:ℝ)*a l = 0 by unfold triple at h; exact_mod_cast h,mul_zero]
      unfold triple
      exact_mod_cast (show ∑ l, (normal (y i) (y j) l:ℝ)*y k l = 0 by
        simp_rw [he _,mul_add,sum_add_distrib,e _ h1 r,e _ h2 1,add_zero])
    exact (eq_of_subset_of_card_le (by simp [insert_subset_iff,S,h1,h2,h3] :
      ({i,j,k} : Finset I) ⊆ S) (by simpa [hij,hik,hjk'] using cap)).symm
  have outside (l) (hl : l ∉ S) : t l = 0 :=
    le_antisymm (le_of_not_gt fun hp => hl (mem_filter.mpr ⟨mem_univ _,hf _ hp⟩)) (ht.1 l).1
  have under l : t l < w l := by
    by_cases e : t l = 0
    · rw [e]; exact (hw _).1
    exact (ht.1 l).2.1 e
  have e (l) : (t i+t k*r)*y i l+(t j+t k)*y j l =
      ((z i:ℝ)+z k*r)*y i l+((z j:ℝ)+z k)*y j l := by
    have h := ht.2.2 l
    rw [eval_apply,← sum_subset (subset_univ S) (fun m _ hm => by rw [outside _ hm,zero_mul]),
      ← sum_subset (s₁ := S) (s₂ := univ) (f := fun m => z m*y m l) (subset_univ _)
        (fun m _ hm => by rw [(ht.1 m).2.2 (outside m hm),zero_mul]),hs] at h
    simp only [sum_insert (show i ∉ ({j,k} : Finset I) by simp [hij,hik]),
      sum_insert (show j ∉ ({k} : Finset I) by simp [hjk']),sum_singleton,Int.cast_add,
      Int.cast_mul,he l] at h
    linarith
  obtain ⟨h1,h2⟩ := two_unique (ap i j hij) e
  have le : 0 ≤ z j+z k ∧ z j+z k < 1 := by
    exact_mod_cast (show (0:ℝ) ≤ z j+(z k:ℝ) ∧ (z j:ℝ)+z k < 1 by
      constructor <;> linarith [(ht.1 j).1,(ht.1 k).1,under j,under k])
  have eq : (z j:ℝ)+z k = 0 := by exact_mod_cast (show z j+z k = 0 by omega)
  have tj : t j = 0 := by linarith [(ht.1 j).1,(ht.1 k).1]
  have tk : t k = 0 := by linarith [(ht.1 j).1,(ht.1 k).1]
  rw [tk,(ht.1 k).2.2 tk] at h1
  simp only [Int.cast_zero,zero_mul,add_zero] at h1
  have zi : 0 ≤ z i ∧ z i < 1 := by
    exact_mod_cast (show (0:ℝ) ≤ z i ∧ (z i:ℝ) < 1 by
      constructor <;> linarith [(ht.1 i).1,under i,(hw i).2])
  have ti : t i = 0 := by rw [h1,show z i = 0 by omega,Int.cast_zero]
  apply ht.2.1.ne'
  refine sum_eq_zero fun l _ => ?_
  by_cases hl : l ∈ S
  · simp [hs] at hl; rcases hl with rfl|rfl|rfl <;> assumption
  exact outside _ hl

def Survives (y : I → XYZ) (w : I → ℝ) (c : I → ZMod q) (A : Finset (ZMod q)) :=
  ∀ d : I → ℝ, (∀ l, 0 ≤ d l ∧ d l < w l) → (∑ l, d l) ≤ 1 →
    ∀ x ∈ A, ∃ t z, Witness y (w-d) t z ∧ eval c z = x

theorem Diagonal.trim (hd : Diagonal y i j k r) (hw : ∀ l, 0 < w l ∧ w l < 1)
    (hik' : r*(1-w k) < w i) (hjk' : 1 < w j+w k)
    (hs : 0 < s) (hs' : 2*s ≤ 1) :
    ∃ d : I → ℝ, (∀ l, 0 ≤ d l ∧ d l < w l) ∧ (∑ l, d l) ≤ 1 ∧
      (w-d) j+(w-d) k ≤ 1 ∧
      ∃ u : I → ℝ, (∀ l, 0 ≤ u l ∧ u l ≤ d l) ∧ ∀ l, ∑ m, u m*y m l = s*y k l := by
  classical
  obtain ⟨hij,hik,hjk,hr,hr',he⟩ := hd
  by_cases h : s < w k
  · let b := max s (w j+w k-1)
    have hb : b < w k := max_lt h (by linarith [(hw j).2])
    have le : s ≤ b := le_max_left ..
    refine ⟨Pi.single k b,fun l => ?_,by simpa using hb.le.trans (hw k).2.le,?_,
      Pi.single k s,fun l => ?_,by intro l; simp [Pi.single_apply,ite_mul]⟩
    · by_cases e : l = k
      · subst l; simp [hb,hs.le.trans le]
      simp [e,hw]
    · simp [hjk]
      linarith [show w j+w k-1 ≤ b from le_max_right ..]
    by_cases e : l = k <;> simp [e,hs.le,le]
  let d := tri i j k (s*r) s 0
  have le : s*r ≤ s := mul_le_of_le_one_right hs.le hr'
  have nn := tri_nonneg (i := i) (j := j) (k := k) (mul_pos hs hr).le hs.le le_rfl
  refine ⟨d,fun l => ⟨nn _,?_⟩,by unfold d; rw [tri_total]; linarith,?_,
    d,fun l => ⟨nn _,le_rfl⟩,fun l => by unfold d; rw [tri_sum,he l]; ring⟩
  · by_cases e : l = i
    · subst l; simp [d,tri,hij]; nlinarith
    by_cases e' : l = j
    · subst l; simp [d,tri,e]; linarith
    simp [d,tri,e,e',hw]
  simp [d,tri,hij.symm,hik.symm,hjk.symm]
  linarith [(hw j).2]

theorem Diagonal.step_zero (hd : Diagonal y i j k r) (ap : Apart y)
    (hv : Vertex y) (hn : ∀ l, y l ≠ 0) (hw : ∀ l, 0 < w l ∧ w l < 1)
    (hik' : r*(1-w k) < w i) (hjk' : 1 < w j+w k)
    (ht : Trapped y w c A) (hp : ∀ x, (∀ b ∈ A, b+x ∈ A) → x = 0)
    (hs : Survives y w c A) (hf : FirstStep y k a s) (hs' : 2*s ≤ 1) :
    eval c a = 0 := by
  classical
  obtain ⟨d,hd',hcost,hrem,u,hu,he⟩ := hd.trim hw hik' hjk' hf.1 hs'
  have rem (l) : 0 < (w-d) l ∧ (w-d) l < 1 :=
    ⟨sub_pos.mpr (hd' l).2,(sub_le_self _ (hd' l).1).trans_lt (hw l).2⟩
  obtain ⟨hij,hik,hjk,hr,_,hvx⟩ := id hd
  apply hp
  intro b hb
  obtain ⟨t,z,hz,rfl⟩ := hs d hd' hcost b hb
  obtain ⟨l,hl,hne⟩ := hd.outside ap hv hn rem hrem hz
  let v := tri i j k (s*r) s 0
  have nn (m) : 0 ≤ v m := tri_nonneg (mul_pos hf.1 hr).le hf.1.le le_rfl _
  have under (m) : 0 ≤ (t+u) m ∧ (t+u) m < w m := by
    have hl : t m < (w-d) m := by
      by_cases hh : t m = 0
      · rw [hh]; exact (rem m).1
      exact (hz.1 m).2.1 hh
    exact ⟨add_nonneg (hz.1 m).1 (hu m).1,lt_of_le_of_lt
      (add_le_add_right (hu m).2 _) (lt_sub_iff_add_lt.mp hl)⟩
  have eq (m) : ∑ n, (t+u) n*y n m = (eval y (z+a) m:ℝ) := by
    simp only [Pi.add_apply,add_mul,sum_add_distrib,hz.2.2,he,map_add,Int.cast_add,hf.2.1]
  have interior : InteriorCounts y (t+v) :=
    interior_three (i := i) (j := j) (k := l)
      (add_pos_of_nonneg_of_pos (hz.1 i).1 (by simp [v,tri,hij,mul_pos hf.1 hr]))
      (add_pos_of_nonneg_of_pos (hz.1 j).1 (by simp [v,tri,hij.symm,hf.1]))
      (add_pos_of_pos_of_nonneg hl (nn l)) hne
  obtain ⟨b,hb,_,hm⟩ := mix_counts under (fun m => add_nonneg (hz.1 m).1 (nn m)) one_pos
  have hx (m) : ∑ n, (t+u) n*y n m = ∑ n, (t n+v n)*y n m := by
    simp only [Pi.add_apply,add_mul,sum_add_distrib,he,v,tri_sum,hvx m]
    ring
  rw [← map_add]
  apply ht.interior (t := b) (fun m => ⟨(hb m).1,(hb m).2.1⟩) _ _
    (fun m => (hm _ (hx m)).trans (eq m))
  · obtain ⟨f,hf',he'⟩ := interior
    exact ⟨f,fun m h => hf' m ((hb m).2.2 h).1,he'⟩
  exact sum_pos' (fun m _ => (hb m).1) ⟨l,mem_univ _,(hb l).1.lt_of_ne fun h =>
    (add_pos_of_pos_of_nonneg hl (nn l)).ne' ((hb l).2.2 h.symm).1⟩

theorem Diagonal.obstruction (hd : Diagonal y i j k r) (ap : Apart y)
    (hv : Vertex y) (hn : ∀ l, y l ≠ 0) (hw : ∀ l, 0 < w l ∧ w l < 1)
    (hik' : r*(1-w k) < w i) (hjk' : 1 < w j+w k)
    (ht : Trapped y w c A) (h0 : 0 ∉ A) (hp : ∀ x, (∀ b ∈ A, b+x ∈ A) → x = 0)
    (hs : Survives y w c A) (hf : FirstStep y k a s) (hs' : 2*s ≤ 1) : False := by
  classical
  have zero := hd.step_zero ap hv hn hw hik' hjk' ht hp hs hf hs'
  obtain ⟨d,he⟩ := hf.unit.2.2
  have eq : eval c (d • a) = c k := by
    suffices rel : eval c (d • a-Pi.single k 1) = 0 by
      simpa [eval,Pi.single_apply] using sub_eq_zero.mp (show eval c (d • a)-eval c (Pi.single k 1) = 0
        by rwa [← map_sub])
    have step : eval c (a+(d • a-Pi.single k 1)) = 0 := by
      apply hd.step_zero ap hv hn hw hik' hjk' ht hp hs _ hs'
      have hv' : eval y (a+(d • a-Pi.single k 1)) = eval y a := by
        rw [map_add,map_sub,map_zsmul,← he,show eval y (Pi.single k 1) = y k by simp [eval,Pi.single_apply],
          sub_self,add_zero]
      unfold FirstStep; rw [hv']; exact hf
    rw [map_add,zero,zero_add] at step
    exact step
  obtain ⟨hij,hik,hjk,hr,hr',e⟩ := hd
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min (show 1-w k < w i/r by
    rw [lt_div_iff₀ hr,mul_comm]; exact hik')
    (show 1-w k < w j by linarith))
  have hpos : 0 < x := (sub_pos.mpr (hw k).2).trans hx
  have xi := (lt_min_iff.mp hx').1
  have xj := (lt_min_iff.mp hx').2
  have xk : 0 < 1-x := sub_pos.mpr (xj.trans (hw j).2)
  let t := tri i j k (x*r) x (1-x)
  have hwit : Witness y w t (Pi.single k 1) := by
    refine ⟨fun l => ⟨tri_nonneg (mul_pos hpos hr).le hpos.le xk.le l,fun _ => ?_,fun h => ?_⟩,
      by unfold t; rw [tri_total]; positivity,fun l => ?_⟩
    · by_cases hi : l = i
      · subst l; simpa [t,tri,hij,hik] using (lt_div_iff₀ hr).mp xi
      by_cases hj : l = j
      · subst l; simpa [t,tri,hij.symm,hjk] using xj
      by_cases hk : l = k
      · subst l; simp [t,tri,hik.symm,hjk.symm]; linarith
      simp [t,tri,hi,hj,hk,hw]
    · by_cases h' : l = k
      · subst l; simp [t,tri,hik.symm,hjk.symm,xk.ne'] at h
      simp [h']
    unfold t; rw [tri_sum,show eval y (Pi.single k 1) = y k by simp [eval,Pi.single_apply],e l]
    ring
  have hh : c k ∈ A := by simpa [eval,Pi.single_apply] using ht _ _ hwit
  rw [← eq,map_zsmul,zero,smul_zero] at hh
  exact h0 hh

end UniformCount.Columns
