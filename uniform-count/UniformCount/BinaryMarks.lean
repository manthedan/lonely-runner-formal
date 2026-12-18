module

public import UniformCount.LabelMoment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! Two permitted marks force descent to the lattice. Except at order
three, their binary labels satisfy the exact reflection equations. -/

@[expose] public section
namespace UniformCount.Columns
open Finset SiteFrame

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

namespace Tight
variable (H : Tight y w c A)
include H

theorem descends_two (hA : A.card = 2) (u b : I → ℤ) (he : eval y u = eval y b) :
    eval c u = eval c b := by
  classical
  obtain ⟨t,z,ht,hp⟩ := H.interior
  let δ := eval c u-eval c b
  have shift (n : ℤ) : eval c z+n • δ ∈ A := by
    have h : Witness y w t (z+n • (u-b)) := ⟨fun i => ⟨(ht.1 i).1,(ht.1 i).2.1,
      fun e => ((hp i).ne' e).elim⟩,ht.2.1,by simp only [map_add,map_zsmul,map_sub,he,sub_self,smul_zero,add_zero,ht.2.2,implies_true]⟩
    simpa only [map_add,map_zsmul,map_sub] using H.trap _ _ h
  by_contra hn
  have ne : eval c z ≠ eval c z+δ := by simpa [δ] using sub_ne_zero.mpr hn
  have h0 := H.trap _ _ ht
  have h1 : eval c z+δ ∈ A := by simpa using shift 1
  have eq := eq_of_subset_of_card_le (show ({eval c z,eval c z+δ} : Finset _) ⊆ A by
    simp [insert_subset_iff,h0,h1]) (by simp [ne,hA])
  apply sub_ne_zero.mpr hn
  apply H.period
  intro a ha
  rw [← eq,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact h1
  simpa [two_smul,add_assoc] using shift 2

theorem labels {a b : ZMod q} (ha : a ≠ b) (he : A = {a,b}) :
    ∃ f : XYZ → ℤ, (∀ x, f x = 0 ∨ f x = 1) ∧
      ∀ t z, Witness y w t z → eval c z = a+f (eval y z) • (b-a) := by
  classical
  let f (x) : ℤ := if ∃ z, eval y z = x ∧ eval c z = a then 0 else 1
  refine ⟨f,fun x => by unfold f; split <;> simp,fun t z ht => ?_⟩
  unfold f
  split
  next h =>
    obtain ⟨d,hd,rfl⟩ := h
    simpa using H.descends_two (by simp [he,ha]) z d hd.symm
  next h =>
    have hm := H.trap _ _ ht
    rw [he,mem_insert,mem_singleton] at hm
    rw [one_smul,add_sub_cancel]
    exact hm.resolve_left (fun e => h ⟨_,rfl,e⟩)

theorem diff_two {a b : ZMod q} (ha : a ≠ b) (he : A = {a,b}) :
    (2:ℤ) • (b-a) ≠ 0 := by
  intro h
  have eq : b-a = 0 := by
    apply H.period
    rw [he]
    intro x hx
    rw [mem_insert,mem_singleton] at hx ⊢
    rcases hx with rfl|rfl
    · right; abel
    left
    calc
      _ = a+(2:ℤ) • (x-a) := by rw [two_smul]; abel
      _ = _ := by rw [h,add_zero]
  exact ha (sub_eq_zero.mp eq).symm

omit H in
theorem small_multiple {δ : ZMod q} (h1 : δ ≠ 0) (h2 : (2:ℤ) • δ ≠ 0)
    (h3 : (3:ℤ) • δ ≠ 0) {l : ℤ} (lo : -3 ≤ l) (hi : l ≤ 3) (e : l • δ = 0) : l = 0 := by
  rcases show l = -3 ∨ l = -2 ∨ l = -1 ∨ l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [neg_smul,neg_eq_zero,one_smul,h1,h2,h3] at e ⊢

theorem preserves_binary {a b : ZMod q} (ha : a ≠ b) (he : A = {a,b})
    (h3 : (3:ℤ) • (b-a) ≠ 0)
    {f : XYZ → ℤ} (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hc : ∀ t z, Witness y w t z → eval c z = a+f (eval y z) • (b-a)) :
    Preserves y w f := by
  intro X hx i d hd e
  choose T Z ht hz using hx
  obtain ⟨u,g,hu,hg⟩ := hd
  have eq : eval y (∑ j, Z j) = eval y (g+g+(Z i+Z i)) := by
    simp only [map_add,map_sum,hz,hg,e]
  have hh := H.descends_two (by simp [he,ha]) _ _ eq
  simp only [map_sum,map_add,fun j => hc _ _ (ht j),hz,hc _ _ hu,hg,sum_add_distrib,
    ← sum_smul,sum_const,card_univ,Fintype.card_fin] at hh
  have bound : 0 ≤ ∑ j ∈ univ.erase i, f (X j) ∧ ∑ j ∈ univ.erase i, f (X j) ≤ 3 := by
    have le := sum_le_sum (s := univ.erase i) fun j _ => show f (X j) ≤ 1 by
      rcases hf (X j) with h|h <;> omega
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
    norm_num only [nsmul_eq_mul,mul_one] at le
    exact ⟨sum_nonneg fun j _ => by rcases hf (X j) with h|h <;> omega,le⟩
  apply sub_eq_zero.mp
  have h := sum_erase_add univ (fun j => f (X j)) (mem_univ i)
  have hdi := hf d
  have hii := hf (X i)
  apply small_multiple (sub_ne_zero.mpr ha.symm) (H.diff_two ha he) h3 (by omega) (by omega)
  rw [sub_smul,add_smul,add_smul,add_smul]
  linear_combination (norm := abel) hh

end Tight


theorem Tight.order_three (H : Tight y w c A) (hA : A.card = 2) :
    ∃ a : ZMod q, a ≠ 0 ∧ (3:ℤ) • a = 0 ∧ A = {a,-a} := by
  obtain ⟨a,b,ha,he⟩ := card_eq_two.mp hA
  obtain ⟨t,z,ht,hp⟩ := H.interior
  obtain ⟨f,hf,hc⟩ := H.labels ha he
  obtain ⟨l,hl,hl'⟩ := H.origin_label ht hp (H.descends_two hA) f a (b-a) hc
  have na : a ≠ 0 := fun h => H.avoid (by rw [he,← h]; simp)
  have nb : b ≠ 0 := fun h => H.avoid (by rw [he,← h]; simp)
  have hn : l ≠ 0 ∧ l ≠ 1 := by
    constructor
    · rintro rfl; simp [na] at hl
    rintro rfl; simp [nb] at hl
  have h3 : (3:ℤ) • (b-a) = 0 := by
    by_contra h
    obtain ⟨L,D,d,hD,hL⟩ := H.lift_label ht hp (H.preserves_binary ha he h hf hc)
    have hm : 5 < ∑ i, w i := by have h := H.weight; norm_num [hA] at h; exact h
    have ho := binary_moment hm L D d (fun x hx => by
      rw [← hL x hx]; rcases hf x with e|e <;> simp [e])
    rw [← hl' L D d hL] at ho
    rcases ho with h|h
    · exact hn.1 ((mul_eq_zero.mp h).resolve_left hD)
    exact hn.2 (mul_left_cancel₀ hD (h.trans (mul_one _).symm))
  have e : a+(l%3) • (b-a) = 0 := by
    have hh := hl
    conv at hh => lhs; rhs; lhs; rw [← Int.emod_add_mul_ediv l 3]
    rw [add_smul,mul_smul,smul_comm,h3,smul_zero,add_zero] at hh
    exact hh
  rcases show l%3 = 0 ∨ l%3 = 1 ∨ l%3 = 2 by omega with h|h|h
  · simp [h,na] at e
  · simp [h,nb] at e
  rw [h,two_smul] at e
  have hba : b-a = a := by
    calc
      _ = (3:ℤ) • (b-a)-((b-a)+(b-a)) := by abel
      _ = a := by rw [h3,zero_sub,← eq_neg_of_add_eq_zero_left e]
  have hn' : b = -a := by
    apply eq_neg_of_add_eq_zero_left
    linear_combination (norm := abel) e - hba
  exact ⟨a,na,hba ▸ h3,by rw [he,hn']⟩

end UniformCount.Columns
