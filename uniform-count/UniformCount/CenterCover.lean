module

public import UniformCount.CenterEnergy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict planar covering with no restriction on the translate. -/

@[expose] public section
noncomputable section
namespace UniformCount.Center
open Finset
open Planar (Point)

variable {I : Type} [Fintype I] {v : I → Point} {p q r : Point} {a : Vec} {b : ℝ}

@[simp] theorem det_neg (p q : Point) : det p (-q) = -det p q := by simp [det]; ring
@[simp] theorem det_neg_left (p q : Point) : det (-p) q = -det p q := by simp [det]; ring
@[simp] theorem mass_neg (v : I → Point) (w : I → ℝ) (p : Point) :
    mass v w (-p) = mass v w p := by simp [mass,line]

theorem Frame.choice (h : Frame p q) (hp : |det p r| ≤ 1) (hq : |det q r| ≤ 1)
    (hn : det p r ≠ 0) (hn' : det q r ≠ 0) :
    r = p+q ∨ r = -(p+q) ∨ r = q+(-p) ∨ r = -(q+(-p)) := by
  rw [abs_le] at hp hq
  have e := (h.coords r).symm
  rw [det_swap r q] at e
  rcases show det p r = 1 ∨ det p r = -1 by omega with a|a <;>
    rcases show det q r = 1 ∨ det q r = -1 by omega with d|d <;>
    rw [a,d] at e <;> simp only [neg_neg,neg_smul,one_smul] at e <;>
    rw [e]
  · exact .inr (.inr (.inl (by abel)))
  · exact .inl rfl
  · exact .inr (.inl (by abel))
  exact .inr (.inr (.inr (by abel)))

theorem Frame.third (h : Frame p q) (hp : |det p r| ≤ 1) (hq : |det q r| ≤ 1)
    (he : |det (p+q) r| ≤ 1) :
    det p r = 0 ∨ det q r = 0 ∨ det (p+q) r = 0 := by
  by_cases e : det p r = 0
  · exact .inl e
  by_cases f : det q r = 0
  · exact .inr (.inl f)
  right; right
  have hh : det (p+q) (q+ -p) = 2 := by
    simp only [Frame,det,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at *
    linarith
  rcases h.choice hp hq e f with rfl|rfl|rfl|rfl
  · exact det_self _
  · rw [det_neg,det_self,neg_zero]
  · rw [hh] at he; norm_num at he
  rw [det_neg,hh] at he; norm_num at he

theorem Lost.cover (h : Lost v b a) (hl : Light v b) (hb : 0 ≤ b)
    (hm : 2 < Fintype.card I*b) (hd : ∀ i j, |det (v i) (v j)| ≤ 1) : False := by
  classical
  let w (_ : I) := b
  have hw (i) : 0 ≤ w i := hb
  have big : 2 < ∑ i, w i := by simpa [w] using hm
  have outside (p q) (hf : Frame p q) (s t) (hg : Frame s t) :
      ∃ i, det p (v i) ≠ 0 ∧ det s (v i) ≠ 0 := by
    by_contra! hn
    have le : ∑ i, w i ≤ mass v w p + mass v w s := by
      simp only [mass,line,sum_filter,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases e : det p (v i) = 0
      · split_ifs <;> linarith [hw i]
      simp [e,hn i e]
    have h1 : mass v w p < 1 := hl _ _ hf
    have h2 : mass v w s < 1 := hl _ _ hg
    linarith
  obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, w i ≠ 0 by linarith)
  obtain ⟨p,q,hf,d,hd',ei⟩ := frame_of_ne (h.1 i)
  obtain ⟨j,he,_⟩ := outside p q hf p q hf
  have hn : det (v i) (v j) ≠ 0 := by
    rw [ei,det_swap,det_mul,det_swap]; exact neg_ne_zero.mpr (mul_ne_zero hd'.ne' (neg_ne_zero.mpr he))
  obtain ⟨u,l,fr⟩ : ∃ u l, Frame (v u) (v l) := by
    have := abs_le.mp (hd i j)
    rcases show det (v i) (v j) = 1 ∨ det (v i) (v j) = -1 by omega with e|e
    · exact ⟨i,j,e⟩
    exact ⟨j,i,by unfold Frame; rw [det_swap,e]; norm_num⟩
  have use {x y} (f : Frame x y) (hs : ∀ k, |det x (v k)| ≤ 1)
      (ht : ∀ k, |det y (v k)| ≤ 1) (hz : ∀ k, |det (x+y) (v k)| ≤ 1) : False := by
    apply h.2
    apply f.triple_hit hw h.1 (hl _ _ f).le (hl _ _ f.flip).le (hl _ _ f.diagonal).le _ a
    apply big.trans_le
    simp only [mass,line,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have := f.third (hs k) (ht k) (hz k)
    split_ifs <;> first | linarith [hw k] | tauto
  obtain ⟨m,e1,e2⟩ := outside _ _ fr _ _ fr.flip
  rcases fr.choice (hd u m) (hd l m) e1 e2 with e|e|e|e
  · exact use fr (hd u) (hd l) (e ▸ hd m)
  · exact use fr (hd u) (hd l) (by simpa only [e,det_neg_left,abs_neg] using hd m)
  · exact use fr.flip (hd l) (by simpa using hd u) (e ▸ hd m)
  exact use fr.flip (hd l) (by simpa using hd u) (by simpa only [e,det_neg_left,abs_neg] using hd m)

theorem cover {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hm : 2 < ∑ i, w i) (hc : ∀ p q, Frame p q → mass v w p ≤ 1) (a : Vec) :
    ∃ x, Hit v w a x := by
  classical
  by_contra hf
  obtain ⟨N,hN⟩ := exists_nat_gt (((Fintype.card I:ℝ)+2) / ((∑ i, w i)-2))
  have hNp : (0:ℝ) < N := lt_of_le_of_lt (by have := sub_pos.mpr hm; positivity) hN
  let k i := ⌊(N:ℝ)*w i⌋₊
  let b := 1/(N:ℝ)
  let J := Σ i, Fin (k i)
  let f (j : J) := v j.1
  have hb : 0 < b := by unfold b; positivity
  have low (i) : k i*b ≤ w i := by
    unfold b; rw [← mul_div_assoc,mul_one,div_le_iff₀ hNp,mul_comm (w i)]
    exact Nat.floor_le (mul_nonneg hNp.le (hw i))
  have big : 2+2*b < Fintype.card J*b := by
    have h := sum_lt_sum_of_nonempty (s := univ)
      (show (univ : Finset I).Nonempty by
        by_contra! hh; rw [hh,sum_empty] at hm; linarith)
      (fun i _ => Nat.lt_floor_add_one ((N:ℝ)*w i))
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    unfold J b
    rw [Fintype.card_sigma,Nat.cast_sum,← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]
    simp only [Fintype.card_fin]
    rw [← lt_sub_iff_add_lt,div_sub_div_same,lt_div_iff₀ hNp]
    unfold k
    linarith [(div_lt_iff₀ (sub_pos.mpr hm)).mp hN]
  have lost : Lost f b a := by
    refine ⟨fun j => hn j.1,?_⟩
    rintro ⟨x,t,ht,he⟩
    apply hf
    refine ⟨x,fun i => ∑ j, t ⟨i,j⟩,fun i => ?_,?_⟩
    · apply le_trans _ (low i)
      apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by norm_num : (0:ℝ) ≤ 2)).trans
      rw [mul_sum]
      simpa using sum_le_sum (s := univ) (fun (j : Fin (k i)) _ => ht ⟨i,j⟩)
    unfold mix at *
    rw [Fintype.sum_sigma] at he
    simp only [sum_smul]; exact he
  have light : Light f b := by
    intro p q h
    by_contra! h1
    have hle : mass f (fun _ => b) p ≤ mass v w p := by
      simp only [mass,line,sum_filter,f]
      rw [Fintype.sum_sigma]
      refine sum_le_sum fun i _ => ?_
      by_cases e : det p (v i) = 0 <;> simp [e,low]
    have h2 := side_bound (w := fun _ => b) (fun _ => hb.le) f p
    rw [sum_const,card_univ,nsmul_eq_mul] at h2
    exact lost.2 (h.hit (fun _ => hb.le) lost.1 h1 (by linarith [hc p q h]) a)
  obtain ⟨u,hu,hl,hd⟩ := minimize lost light hb.le big
  exact hu.cover hl hb.le (by linarith) hd

end UniformCount.Center
