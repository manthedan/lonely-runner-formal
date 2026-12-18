module

public import UniformCount.CheapMark
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rearrange a cheap representation on a three-column face. Spend
enough on one of the two coordinates to leave at most one unit in
that coordinate, so no supported site can remain. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w t u : I → ℝ}
  {z b : I → ℤ} {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}
  {i j k : I} {r : ℝ}

namespace Diagonal
variable [DecidableEq I] (h : Diagonal y i j k r)
include h

omit [Fintype I] in
theorem at_tri {a b d : ℝ} :
    tri i j k a b d i = a ∧ tri i j k a b d j = b ∧ tri i j k a b d k = d := by
  obtain ⟨hij,hik,hjk,_⟩ := h
  simp [tri,hij,hik,hjk,hij.symm,hik.symm,hjk.symm]

omit [Fintype I] in
theorem under (hw : ∀ l, 0 < w l) {a b d : ℝ}
    (ha : a < w i) (hb : b < w j) (hd : d < w k) : ∀ m, tri i j k a b d m < w m := by
  intro m
  obtain ⟨ei,ej,ek⟩ := h.at_tri (a := a) (b := b) (d := d)
  by_cases hi : m = i
  · rwa [hi,ei]
  by_cases hj : m = j
  · rwa [hj,ej]
  by_cases hk : m = k
  · rwa [hk,ek]
  simp [tri,hi,hj,hk,hw]

theorem sum (hc : Confined {i,j,k} t) (f : I → ℝ) :
    ∑ m, t m*f m = t i*f i + t j*f j + t k*f k := by
  obtain ⟨hij,hik,hjk,_⟩ := h
  rw [hc.sum,sum_insert (by simp [hij,hik]),sum_pair hjk,add_assoc]

theorem total (hc : Confined {i,j,k} t) : ∑ m, t m = t i+t j+t k := by
  simpa using h.sum hc (fun _ => 1)

theorem clear (hw : ∀ l, 0 < w l ∧ w l < 1) (hi : w i ≤ r)
    (ht : Cheap y w t z) (hc : Confined {i,j,k} t) :
    ∃ d : I → ℝ, (∀ l, 0 ≤ d l ∧ d l < w l) ∧ (∑ l, d l) ≤ 1 ∧
      (∃ u : I → ℝ, (∀ l, 0 ≤ u l ∧ u l ≤ d l) ∧ ∀ l, ∑ m, u m*y m l = (eval y z l:ℝ)) ∧
      (w j-d j + (w k-d k) ≤ 1 ∨ w i-d i + (w k-d k)*r ≤ r) := by
  by_cases e : w j+w k-1 ≤ t j+t k
  · exact ⟨t,ht.fit,ht.cost,⟨t,fun l => ⟨(ht.fit l).1,le_rfl⟩,ht.value⟩,.inl (by linarith)⟩
  have hr := h.2.2.2.1
  have hr' := h.2.2.2.2.1
  have pos (l) := (hw l).1
  obtain ⟨ti,ti'⟩ := ht.fit i
  obtain ⟨tj,tj'⟩ := ht.fit j
  obtain ⟨tk,tk'⟩ := ht.fit k
  have small : t j+t k < w k := by linarith [(hw j).2]
  rcases le_total (t i) (t j*r) with le|le
  · let a := t i/r
    have ha : 0 ≤ a := div_nonneg ti hr.le
    have le' : a ≤ t j := (div_le_iff₀ hr).mpr le
    have ea : a*r = t i := div_mul_cancel₀ _ hr.ne'
    let s := t j-a
    let b := w j+w k-1-s
    have hs : 0 ≤ s := sub_nonneg.mpr le'
    have hs' : s < w j := (sub_le_self _ ha).trans_lt tj'
    have lb : t k+a ≤ b := by unfold b s; linarith
    have ub : b < w k := by unfold b; linarith [(hw j).2]
    refine ⟨tri i j k 0 s b,fun l => ⟨tri_nonneg le_rfl hs (by linarith) l,
      h.under pos (pos i) hs' ub l⟩,by rw [tri_total]; unfold b; linarith [(hw j).2,(hw k).2],
        ⟨tri i j k 0 s (t k+a),fun l =>
      ⟨tri_nonneg le_rfl hs (by linarith) l,?_⟩,fun l => ?_⟩,.inl ?_⟩
    · unfold tri; simp only [Pi.add_apply,Pi.single_apply]; split_ifs <;> linarith
    · rw [tri_sum,← ht.value,h.sum hc,h.2.2.2.2.2 l,← ea]; unfold s; ring
    rw [h.at_tri.2.1,h.at_tri.2.2]; unfold b; linarith
  let a := t i-t j*r
  let s := t j+t k
  let d := max a (w i-(1-w k+s)*r)
  have ha : 0 ≤ a := sub_nonneg.mpr le
  have ha' : a < w i := (sub_le_self _ (mul_nonneg tj hr.le)).trans_lt ti'
  have hs : 0 ≤ s := add_nonneg tj tk
  have hd : a ≤ d := le_max_left ..
  have hd' : d < w i := max_lt ha' (sub_lt_self _ (mul_pos (by linarith [(hw k).2]) hr))
  have hd2 : w i-(1-w k+s)*r ≤ d := le_max_right ..
  have cost : d+s ≤ 1 := by
    have ht' := ht.cost
    rw [h.total hc] at ht'
    rw [← le_sub_iff_add_le]
    refine max_le (by unfold a s; nlinarith) ?_
    have hh : s < 1 := small.trans (hw k).2
    nlinarith [(hw k).2]
  refine ⟨tri i j k d 0 s,fun l => ⟨tri_nonneg (ha.trans hd) le_rfl hs l,
    h.under pos hd' (pos j) small l⟩,by rw [tri_total,add_zero]; exact cost,
    ⟨tri i j k a 0 s,fun l => ⟨tri_nonneg ha le_rfl hs l,?_⟩,fun l => ?_⟩,.inr ?_⟩
  · unfold tri; simp only [Pi.add_apply,Pi.single_apply]; split_ifs <;> linarith
  · rw [tri_sum,← ht.value,h.sum hc,h.2.2.2.2.2 l]; unfold a s; ring
  rw [h.at_tri.1,h.at_tri.2.2]; linarith

end Diagonal

theorem Tight.cheap_zero (H : Tight y w c A) (ht : Cheap y w t z) : eval c z = 0 := by
  classical
  by_contra hn
  obtain ⟨a,b,hab,pa,pb⟩ := H.multi ht hn
  obtain ⟨S,s,g,hs,hc,hcs,hg,_⟩ := H.surviving_plane ht hn ht.fit ht.cost
    (fun i => ⟨(ht.fit i).1,le_rfl⟩) ht.value
  have cap := H.size hs (hc.mem pa) (hc.mem pb) hab
  obtain ⟨i,hi,j,hj,k,hk,r,h⟩ := H.hv.triangle H.hi H.hn (H.three hg hcs cap).1
    (fun l hl m hm n h' => (hs l hl m hm n).mpr (.inl h'))
  have eq := h.eq_set hi hj hk cap
  have le := H.axis_bound h hg (eq ▸ hcs)
  obtain ⟨d,hd,hcost,⟨u,hu,he⟩,he'⟩ := h.clear H.hw le ht (eq ▸ hc)
  obtain ⟨T,v,x,hf,hct,hcv,hx,fit⟩ := H.surviving_plane ht hn hd hcost hu he
  have same := hf.same hs (hct.mem pa) (hct.mem pb) (hc.mem pa) (hc.mem pb) hab
  obtain ⟨axis,_,ax,pi,pk⟩ := H.axis h hx ((same.trans eq) ▸ hcv)
  rcases he' with h'|h'
  · linarith [fit j,fit k]
  have lb := H.min_axis h (x i) (x k) (by rw [← ax]; exact add_pos pi (mul_pos pk h.2.2.2.1))
  linarith [fit i,mul_lt_mul_of_pos_right (fit k) h.2.2.2.1]

end UniformCount.Columns
