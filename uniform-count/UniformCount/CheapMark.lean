module

public import UniformCount.AxisCoordinates
public import UniformCount.CenterOpen
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A cheap global site need not be supported. If it has nonzero mark,
each admissible removal covering it must leave a supported site on
a common face. Two active columns pin down that face. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w t u d F : I → ℝ}
  {z b : I → ℤ} {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {S T : Finset I}

structure Cheap (y : I → XYZ) (w t : I → ℝ) (z : I → ℤ) : Prop where
  fit : ∀ i, 0 ≤ t i ∧ t i < w i
  pos : 0 < ∑ i, t i
  cost : ∑ i, t i ≤ 1
  value : ∀ l, ∑ i, t i*y i l = (eval y z l:ℝ)

theorem Cheap.hull (h : Cheap y w t z) : HullPoint y z t :=
  ⟨fun i => (h.fit i).1,h.cost,h.value⟩

theorem Cheap.scale (h : Cheap y w t z) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (he : ∀ l, (eval y b l:ℝ) = r*eval y z l) : Cheap y w (fun i => r*t i) b :=
  ⟨fun i => ⟨mul_nonneg hr.le (h.fit i).1,
    (mul_le_of_le_one_left (h.fit i).1 hr').trans_lt (h.fit i).2⟩,
   by rw [← mul_sum]; exact mul_pos hr h.pos,
   by rw [← mul_sum]; exact (mul_le_of_le_one_left h.pos.le hr').trans h.cost,
   fun l => by simp only [mul_assoc,← mul_sum,h.value,he]⟩

omit [Fintype I] in
theorem Flat.same {i j : I} (h : Flat y S) (g : Flat y T)
    (hi : i ∈ S) (hj : j ∈ S) (hi' : i ∈ T) (hj' : j ∈ T) (hne : i ≠ j) : S = T := by
  ext l
  exact ((h _ hi _ hj l).trans (or_iff_left hne)).symm.trans
    ((g _ hi' _ hj' l).trans (or_iff_left hne))

omit [Fintype I] in
theorem Confined.mem {i} (hc : Confined S t) (hi : 0 < t i) : i ∈ S := by
  by_contra he; exact hi.ne' (hc i he)

theorem Cut.confined (h : Cut y F) (ht : ∀ i, 0 ≤ t i) (he : ∑ i, t i*F i = 0) :
    Confined (univ.filter fun i => F i = 0) t := by
  intro i hi
  have hh := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (ht j) (h.pos j))).mp he i
    (mem_univ _)
  exact (mul_eq_zero.mp hh).resolve_right (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))

theorem Respects.congr (hf : Respects y F)
    (he : ∀ l, ∑ i, t i*y i l = ∑ i, u i*y i l) : ∑ i, t i*F i = ∑ i, u i*F i := by
  have h := hf (t-u) (by simp [sub_mul,sum_sub_distrib,he])
  simpa [sub_mul,sum_sub_distrib,sub_eq_zero] using h

namespace Tight
variable (H : Tight y w c A)
include H

theorem pointed (ht : ∀ i, 0 ≤ t i) (hp : 0 < ∑ i, t i)
    (he : ∀ l, ∑ i, t i*y i l = 0) : False := by
  let s i := t i/(∑ j, t j)
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  apply H.hn i
  exact H.hv 0 (available_zero y) s (fun j => div_nonneg (ht j) hp.le)
    (by simp [s,← sum_div,div_self hp.ne'])
    (fun l => by simp [s,div_mul_eq_mul_div,← sum_div,he])
    i (div_pos ((ht i).lt_of_ne (Ne.symm hi)) hp)

theorem open_mark (ho : OpenCounts y w t) (he : ∀ l, ∑ i, t i*y i l = (eval y z l:ℝ)) :
    eval c z ∈ A := by
  obtain ⟨s,hs,hv⟩ := ho
  obtain ⟨i,_,_,_⟩ := H.rank
  exact H.trap s z ⟨fun j => ⟨(hs j).1.le,fun _ => (hs j).2,fun e => ((hs j).1.ne' e).elim⟩,
    sum_pos (fun j _ => (hs j).1) ⟨i,mem_univ _⟩,fun l => (hv l).trans (he l)⟩

theorem multi (ht : Cheap y w t z) (hne : eval c z ≠ 0) :
    ∃ i j, i ≠ j ∧ 0 < t i ∧ 0 < t j := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ht.pos.ne'
  have hp := (ht.fit i).1.lt_of_ne (Ne.symm hi)
  by_contra! he
  apply hne
  apply H.short_zero hp (ht.fit i).2
  intro l
  rw [← ht.value]
  exact sum_eq_single_of_mem i (mem_univ _) fun j _ hj =>
    by rw [(he i j (Ne.symm hj) hp).antisymm (ht.fit j).1,zero_mul]

theorem surviving_plane (ht : Cheap y w t z) (hne : eval c z ≠ 0)
    (hd : ∀ i, 0 ≤ d i ∧ d i < w i) (hc : ∑ i, d i ≤ 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ d i) (he : ∀ l, ∑ i, u i*y i l = (eval y z l:ℝ)) :
    ∃ S s a, Flat y S ∧ Confined S t ∧ Confined S s ∧ Witness y w s a ∧
      ∀ i, s i < w i-d i := by
  classical
  obtain ⟨x,hx,hout⟩ : ∃ x ∈ A, x+eval c z ∉ A := by
    by_contra! e; exact hne (H.period _ e)
  obtain ⟨s,a,hs,rfl⟩ := H.survival d hd hc x hx
  have fit := (hs.lift fun i => sub_pos.mpr (hd i).2).1
  simp only [Pi.sub_apply] at fit
  have under i : 0 ≤ (s+u) i ∧ (s+u) i < w i := by
    simp only [Pi.add_apply]; constructor <;> linarith [fit i,hu i]
  have bad : ¬OpenCounts y w (s+u) := by
    intro h
    apply hout
    rw [← map_add]
    exact H.open_mark h (fun l => by simp [add_mul,sum_add_distrib,hs.2.2,he])
  obtain ⟨F,hf,hh⟩ := separate_edge (fun i => (H.hw i).1) under bad
  have e := hf.law.congr (t := u) (u := t) (fun l => (he l).trans (ht.value l).symm)
  simp only [Pi.add_apply,add_mul,sum_add_distrib,e] at hh
  have pos1 : 0 ≤ ∑ i, s i*F i := sum_nonneg fun i _ => mul_nonneg (fit i).1 (hf.pos i)
  have pos2 : 0 ≤ ∑ i, t i*F i := sum_nonneg fun i _ => mul_nonneg (ht.fit i).1 (hf.pos i)
  exact ⟨_,s,a,hf.flat H.apart,hf.confined (fun i => (ht.fit i).1) (by linarith),
    hf.confined (fun i => (fit i).1) (by linarith),
    ⟨fun i => ⟨(fit i).1,fun _ => by linarith [fit i,hd i],(hs.1 i).2.2⟩,hs.2⟩,
    fun i => (fit i).2⟩

end Tight
end UniformCount.Columns
