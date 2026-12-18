module

public import UniformCount.OrderThree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Descent at three marks. An exceptional mark of order two cannot
be confined to the boundary. Delete the outer rays of a facet carrying
it, and apply the two-mark theorem after doubling the marks. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

namespace Tight
variable (H : Tight y w c A)
include H

theorem zero_double (hA : A.card = 3) {a b d : ZMod q}
    (he : A = {a,a+d,b}) (hd : d+d = 0) : a+a = 0 ∨ b+b = 0 := by
  classical
  by_contra! hn
  have le : ({a+a,b+b} : Finset _).card ≤ 2 := card_le_two
  apply H.small I y w (fun i => (H.hw i).1) q H.hq (c+c) {a+a,b+b} (by omega)
    (by simp [Ne.symm hn.1,Ne.symm hn.2])
    (by have : ((({a+a,b+b} : Finset _).card):ℝ) ≤ 2 := by exact_mod_cast le
        have h := H.weight; rw [hA] at h; norm_num at h; linarith)
  intro t z ht
  have h := H.trap _ _ ht
  rw [he] at h
  simp only [mem_insert,mem_singleton] at h ⊢
  have eq : eval (c+c) z = eval c z+eval c z := by
    change (∑ i, z i • (c+c) i) = _; simp only [Pi.add_apply,smul_add,sum_add_distrib]; rfl
  rw [eq]
  rcases h with h|h|h
  · exact Or.inl (by rw [h])
  · exact Or.inl (by rw [h,add_add_add_comm,hd,add_zero])
  exact Or.inr (by rw [h])

theorem erase_two (hA : A.card = 3) (i j : I) (hn : i ≠ j)
    (a : ZMod q) (ha : a ≠ 0) :
    ∃ t z, Witness y w t z ∧ t i = 0 ∧ t j = 0 ∧ eval c z+eval c z ≠ a := by
  classical
  let W m := if m ∈ ({i,j} : Finset _) then 0 else w m
  have hm : ((2:ℕ):ℝ)+2 < ∑ m, W m := by
    have hh : (∑ m, W m) = ∑ m, w m - (w i+w j) := by
      have e (l) : W l = w l - if l ∈ ({i,j} : Finset _) then w l else 0 := by
        unfold W; split <;> simp
      simp only [e,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_pair hn]
    have hw := H.weight; norm_num [hA] at hw
    norm_num; linarith [(H.hw i).2,(H.hw j).2]
  have hq : 2 ≤ q := by
    let : NeZero q := ⟨H.hq.ne'⟩
    have := card_le_univ A; rw [hA,ZMod.card] at this; omega
  obtain ⟨S,hs,u,s,hu,he,hout⟩ := selection_two I y W
    (fun m => by unfold W; split; exact le_rfl; exact (H.hw m).1.le)
    hm q hq (c+c) {a} (by simp) (by simp [Ne.symm ha])
  have wit : Witness (fun m : S => y m) (fun m : S => W m) s u := by
    refine ⟨fun m => ⟨(hu m).1.le,fun _ => (hu m).2,fun e => ((hu m).1.ne' e).elim⟩,
      sum_pos (fun m _ => (hu m).1) (univ_nonempty_iff.mpr hs.to_subtype),fun l => ?_⟩
    rw [eval_apply]; exact he l
  obtain ⟨t,z,ht,hz⟩ := Witness.extend (y := y) (w := W) S wit (c+c)
  have vanish m (e : W m = 0) : t m = 0 :=
    by_contra fun h => ((ht.1 m).2.1 h).not_ge (by rw [e]; exact (ht.1 m).1)
  refine ⟨t,z,⟨fun m => ⟨(ht.1 m).1,fun h => ((ht.1 m).2.1 h).trans_le ?_,(ht.1 m).2.2⟩,ht.2⟩,
    vanish _ (by simp [W]),vanish _ (by simp [W]),fun h => hout (mem_singleton.mpr ?_)⟩
  · unfold W; split; exact (H.hw m).1.le; exact le_rfl
  change eval (fun i : S => (c+c) i) u = a
  rw [← h,← hz]
  change (∑ i, z i • (c+c) i) = _; simp only [Pi.add_apply,smul_add,sum_add_distrib]; rfl

end Tight


namespace Tight
variable (H : Tight y w c A)
include H

theorem exceptional (hA : A.card = 3) {a b d : ZMod q} (he : A = {a,a+d,b})
    (hd : d+d = 0) (hn : d ≠ 0)
    (bound : ∀ t z, Witness y w t z → eval c z = b → ¬OpenCounts y w t) : False := by
  classical
  let : NeZero q := ⟨H.hq.ne'⟩
  have na : a ≠ 0 := fun e => H.avoid (by rw [he,← e]; simp)
  have h2 : a+a ≠ 0 := by
    intro h
    let : NeZero a := ⟨na⟩
    let : NeZero d := ⟨hn⟩
    have ha := ZMod.val_neg_of_ne_zero a
    have hd' := ZMod.val_neg_of_ne_zero d
    rw [neg_eq_of_add_eq_zero_left h] at ha
    rw [neg_eq_of_add_eq_zero_left hd] at hd'
    have eq : a = d := ZMod.val_injective q (by omega)
    exact H.avoid (by rw [he,eq,hd]; simp)
  have hb := (H.zero_double hA he hd).resolve_left h2
  have edge {t z} (ht : Witness y w t z) (hz : eval c z = b) : ∃ F, Edge y w t z F := by
    obtain ⟨F,hf,hh⟩ := separate_edge (fun m => (H.hw m).1)
      (ht.lift (fun m => (H.hw m).1)).1 (bound _ _ ht hz)
    exact ⟨F,ht,hf,hh⟩
  obtain ⟨m,_,_,_⟩ := H.rank
  obtain ⟨t,z,ht,_,hz⟩ := H.remove m b (by simp [he])
  obtain ⟨F,hf⟩ := edge ht hz
  obtain ⟨i,j,k,r,h,eq⟩ := H.edge_shape hf
  obtain ⟨u,v,hu,hi,hj,hv⟩ := H.erase_two hA i j h.1 _ h2
  have he' : eval c v = b := by
    have hh := H.trap _ _ hu
    simp only [he,mem_insert,mem_singleton] at hh
    rcases hh with e|e|e
    · exact (hv (by rw [e])).elim
    · exact (hv (by rw [e,add_add_add_comm,hd,add_zero])).elim
    exact e
  obtain ⟨G,hg⟩ := edge hu he'
  obtain ⟨_,_,_,_,_,eq'⟩ := H.edge_shape hg
  have hu' : Witness y (w-t) u v := by
    refine ⟨fun l => ⟨(hu.1 l).1,fun hx => ?_,(hu.1 l).2.2⟩,hu.2⟩
    have e : t l = 0 := by
      by_contra hn'
      have hh := (eq l).1.mp ((eq l).2.mpr ((ht.1 l).1.lt_of_ne (Ne.symm hn')))
      simp only [mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl|rfl
      · exact hx hi
      · exact hx hj
      have gk := (eq' l).2.mpr ((hu.1 l).1.lt_of_ne (Ne.symm hx))
      exact ((eq' i).2.mp (vanish hg.cut h gk).1).ne' hi
    simpa [e] using (hu.1 l).2.1 hx
  have hh := H.trap _ _ (ht.plus hu')
  rw [map_add,he',hz,hb] at hh
  exact H.avoid hh

end Tight


theorem Tight.descends_three (H : Tight y w c A) (hA : A.card = 3)
    (u b : I → ℤ) (he : eval y u = eval y b) : eval c u = eval c b := by
  classical
  let d := eval c u-eval c b
  have shift {t z} (ht : Witness y w t z) (ho : OpenCounts y w t) (n : ℤ) :
      eval c z+n • d ∈ A := by
    obtain ⟨s,hs,hp⟩ := H.open_witness ho ht.2.2
    have h : Witness y w s (z+n • (u-b)) := ⟨fun i => ⟨(hs.1 i).1,(hs.1 i).2.1,
      fun e => ((hp i).ne' e).elim⟩,hs.2.1,by
        simp only [map_add,map_zsmul,map_sub,he,sub_self,smul_zero,add_zero,hs.2.2,implies_true]⟩
    simpa only [map_add,map_zsmul,map_sub] using H.trap _ _ h
  by_contra hn
  have nd : d ≠ 0 := sub_ne_zero.mpr hn
  obtain ⟨t,z,ht,hp⟩ := H.interior
  let a := eval c z
  have mem (n : ℤ) : a+n • d ∈ A :=
    shift ht ⟨t,fun m => ⟨hp m,(ht.1 m).2.1 (hp m).ne'⟩,fun _ => rfl⟩ n
  have m0 : a ∈ A := H.trap _ _ ht
  have m1 : a+d ∈ A := by simpa using mem 1
  have m2 : a+d+d ∈ A := by simpa [two_smul,add_assoc] using mem 2
  have ne (x : ZMod q) : x ≠ x+d := by simpa using nd
  have h2 : d+d = 0 := by
    by_contra h
    have hne : a ≠ a+d+d := by simpa [add_assoc] using h
    have sub : ({a,a+d,a+d+d} : Finset _) ⊆ A := by simp [insert_subset_iff,m0,m1,m2]
    have eq := eq_of_subset_of_card_le sub (by simp [hne,ne a,ne (a+d),hA])
    apply nd
    apply H.period
    intro l hl
    rw [← eq] at hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · exact m1
    · exact m2
    simpa [show (3:ℤ) • d = d+d+d by abel,add_assoc] using mem 3
  obtain ⟨l,hl,hl'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,a+d} : Finset _).card < A.card by rw [hA]; exact Nat.lt_succ_of_le card_le_two)
  have sub : ({a,a+d,l} : Finset _) ⊆ A := by simp [insert_subset_iff,m0,m1,hl]
  simp only [mem_insert,mem_singleton,not_or] at hl'
  have eq := eq_of_subset_of_card_le sub (by simp [hA,ne a,Ne.symm hl'.1,Ne.symm hl'.2])
  apply H.exceptional hA eq.symm h2 nd
  intro t z ht hz ho
  apply nd
  apply H.period
  intro j hj
  simp only [← eq,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · exact m1
  · exact m2
  simpa only [one_smul,hz] using shift ht ho 1

end UniformCount.Columns
