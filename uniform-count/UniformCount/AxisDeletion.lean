module

public import UniformCount.SinglePlane
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deleting a whole column is possible after reduction to the smaller
mark counts. Adding back a short step on that ray always gives an
interior representation, forcing the step to have mark zero. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

variable {w t u : I → ℝ} {z b : I → ℤ} {q : ℕ} {c : I → ZMod q}
  {a : ZMod q} {S T : Finset I}

namespace Tight
variable {A : Finset (ZMod q)} (H : Tight y w c A) {r : ℝ}
include H

theorem remove (i : I) (a : ZMod q) (ha : a ∈ A) :
    ∃ t z, Witness y w t z ∧ t i = 0 ∧ eval c z = a := by
  classical
  let S := univ.erase i
  have mass : 3+((A.erase a).card:ℝ) < ∑ m : S, w m := by
    rw [sum_coe_sort]
    have e : ((A.erase a).card:ℝ)+1 = A.card := by exact_mod_cast card_erase_add_one ha
    unfold S; linarith [sum_erase_add univ w (mem_univ i),H.weight,(H.hw i).2]
  by_contra bad
  apply H.small S (fun m => y m) (fun m => w m) (fun m => (H.hw m).1) q H.hq
    (fun m => c m) (A.erase a) (card_lt_card (erase_ssubset ha)) (fun e => H.avoid (mem_erase.mp e).2) mass
  intro t z ht
  let W m := if m = i then 0 else w m
  have e (m : S) : W m = w m := by simp [W,(mem_erase.mp m.property).1]
  obtain ⟨u,b,hu,hb⟩ := Witness.extend (y := y) (w := W) S (s := t) (u := z)
    (by simpa only [e] using ht) c
  have ui : u i = 0 := by
    by_contra ne
    exact (show u i < 0 by simpa [W] using (hu.1 i).2.1 ne).not_ge (hu.1 i).1
  have hu' : Witness y w u b := by
    refine ⟨fun l => ⟨(hu.1 l).1,fun he => ?_,(hu.1 l).2.2⟩,hu.2⟩
    simpa [W,show l ≠ i from fun h => he (h ▸ ui)] using (hu.1 l).2.1 he
  rw [← hb]
  exact mem_erase.mpr ⟨fun e => bad ⟨u,b,hu',ui,e⟩,H.trap _ _ hu'⟩

theorem span_after_removal (ht : Witness y w t z) (hi : t i = 0) :
    ∃ j k, 0 < t j ∧ 0 < t k ∧ triple (y i) (y j) (y k) ≠ 0 := by
  classical
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero ht.2.1.ne'
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  obtain ⟨S,hi',hj',hf⟩ := plane_flat H.apart hij
  have cap := H.size hf hi' hj' hij
  by_contra! he
  apply H.missing ht (S.erase i) (by rw [card_erase_of_mem hi']; omega)
  intro l hl
  by_contra ne
  have z := he j l ((ht.1 j).1.lt_of_ne (Ne.symm hj)) ((ht.1 l).1.lt_of_ne (Ne.symm ne))
  exact hl (mem_erase.mpr ⟨fun e => ne (e ▸ hi),((hf _ hi' _ hj' _).mp z).resolve_right hij⟩)

theorem short_zero (hr : 0 < r) (hu : r < w i)
    (he : ∀ l, (eval y b l:ℝ) = r*y i l) : eval c b = 0 := by
  classical
  apply H.period
  intro a ha
  obtain ⟨t,z,ht,hi,rfl⟩ := H.remove i a ha
  obtain ⟨j,k,hj,hk,det⟩ := H.span_after_removal ht hi
  let u := t+Pi.single i r
  have under m : 0 ≤ u m ∧ u m < w m := by
    by_cases e : m = i
    · subst m; simp [u,hi,hr.le,hu]
    simpa [u,e] using (ht.lift fun m => (H.hw m).1).1 m
  have ui : 0 < u i := by simp [u,hi,hr]
  have pos m (hm : 0 < t m) : 0 < u m := by
    by_cases e : m = i
    · rwa [e]
    simpa [u,e] using hm
  rw [← map_add]
  apply H.trap.interior under (interior_three ui (pos j hj) (pos k hk) det)
    (sum_pos' (fun m _ => (under m).1) ⟨_,mem_univ i,ui⟩)
  intro l
  simp [u,add_mul,sum_add_distrib,Pi.single_apply,ite_mul,ht.2.2,he]

theorem triangle_zero [DecidableEq I] (hd : Diagonal y i j k r) (hi : r < w i) :
    c k = c j := by
  have he := H.short_zero (b := Pi.single k 1-Pi.single j 1) hd.2.2.2.1 hi
    (fun l => by simp [eval_apply,Pi.single_apply,sub_mul,sum_sub_distrib,ite_mul,hd.2.2.2.2.2 l])
  simpa [eval,Pi.single_apply,sub_mul,sum_sub_distrib,ite_mul,sub_eq_zero] using he

theorem axis_bound [DecidableEq I] (hd : Diagonal y i j k r)
    (ht : Witness y w t z) (hc : Confined {i,j,k} t) : w i ≤ r := by
  by_contra! hi
  have zero := H.triangle_zero hd hi
  obtain ⟨hs,_⟩ := H.axis hd ht hc
  obtain ⟨hij,hik,hjk,hr,_,he⟩ := hd
  have pos := (H.three ht hc (by simp [hij,hik,hjk])).2
  let d := t-Pi.single i (t i)
  have eq (l) (hl : l ≠ i) : d l = t l := by simp [d,hl]
  have under (l) : 0 ≤ d l ∧ d l < w l := by
    by_cases e : l = i
    · subst l; simp [d,(H.hw i).1]
    rw [eq l e]; exact (ht.lift (fun m => (H.hw m).1)).1 _
  have cost : ∑ l, d l ≤ 1 := by
    rw [← sum_subset (subset_univ ({i,j,k} : Finset I)) (fun m _ hm => by
      rw [eq _ (fun h => hm (by simp [h])),hc _ hm]),sum_insert (by simp [hij,hik]),
      sum_pair hjk,eq j hij.symm,eq k hik.symm,hs]
    simp [d]
  have nz : eval c z ≠ 0 := fun e => H.avoid (e ▸ H.trap _ _ ht)
  apply nz
  apply H.period
  intro x hx
  obtain ⟨u,b,hu,rfl⟩ := H.survival d under cost x hx
  let n := ⌊(u i+t i)/r⌋
  let g : I → ℤ := Pi.single k (1:ℤ)-Pi.single j (1:ℤ)
  have eg : eval c g = 0 := by simp [g,eval,Pi.single_apply,sub_mul,sum_sub_distrib,ite_mul,zero]
  have ey (l) : (eval y g l:ℝ) = r*y i l := by
    simp [g,eval_apply,Pi.single_apply,sub_mul,sum_sub_distrib,ite_mul,he l]
  let m := n-1
  obtain ⟨s,hs,hs'⟩ : ∃ s : ℤ, 0 < u i+t i-s*r ∧ u i+t i-s*r < w i := by
    have h1 : (n:ℝ)*r ≤ u i+t i := (le_div_iff₀ hr).mp (Int.floor_le _)
    have h2 : u i+t i < ((n:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)
    rcases h1.eq_or_lt with h|h
    · exact ⟨m,by unfold m; push_cast; linarith,by unfold m; push_cast; linarith⟩
    exact ⟨n,by linarith,by linarith⟩
  let v := u+t-Pi.single i (s*r)
  have vi : 0 < v i ∧ v i < w i := by simpa [v] using And.intro hs hs'
  have ve (l) (hl : l ≠ i) : v l = u l+t l := by simp [v,hl]
  have hv : Witness y w v (b+z-s • g) := by
    refine ⟨fun l => ?_,?_,fun l => ?_⟩
    · by_cases h : l = i
      · subst l; exact ⟨vi.1.le,fun _ => vi.2,fun e => (vi.1.ne' e).elim⟩
      rw [ve _ h]
      have h1 := (hu.1 l).1
      have h2 := (ht.1 l).1
      have h3 := (hu.lift (fun m => sub_pos.mpr (under m).2)).1 l
      rw [Pi.sub_apply,eq _ h] at h3
      refine ⟨add_nonneg h1 h2,fun _ => by linarith [h3.2],fun e => ?_⟩
      have t0 : t l = 0 := by linarith
      have u0 : u l = 0 := by linarith
      have h4 : l ∉ ({i,j,k} : Finset I) := fun hh => (pos _ hh).ne' t0
      simp only [mem_insert,mem_singleton,not_or] at h4
      simp [g,(hu.1 l).2.2 u0,(ht.1 l).2.2 t0,h4.2.1,h4.2.2]
    · apply sum_pos' _ ⟨_,mem_univ i,vi.1⟩
      intro l _
      by_cases h : l = i
      · subst l; exact vi.1.le
      rw [ve _ h]; exact add_nonneg (hu.1 l).1 (ht.1 l).1
    rw [map_sub,map_add,map_zsmul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul]
    simp only [v,Pi.sub_apply,Pi.add_apply,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,
      Pi.single_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,hu.2.2,ht.2.2,Int.cast_sub,
      Int.cast_add,Int.cast_mul,Int.cast_id,ey]
    ring
  simpa only [map_sub,map_add,map_zsmul,eg,smul_zero,sub_zero] using H.trap _ _ hv

end Tight

end UniformCount.Columns
