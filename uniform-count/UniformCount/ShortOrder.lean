module

public import UniformCount.TripleLabel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Every coordinate mark belongs to the cyclic subgroup of the
progression step. Identify this subgroup with its own cyclic group,
transporting all sites and the three consecutive forbidden values. -/

@[expose] public section
namespace UniformCount.Columns
open Finset
open Planar (Point)

variable {a b : Point} {u : Seven} {q n : ℕ} {χ : XYZ →+ ZMod q}
  {A : Finset (ZMod q)} {s t : ZMod q}

theorem cyclic_step (s : ZMod q) (hn : addOrderOf s = n) :
    ∃ f : ZMod n →+ ZMod q, Function.Injective f ∧ f 1 = s := by
  have hz : (n:ℤ) • s = 0 := addOrderOf_dvd_iff_zsmul_eq_zero.mp (by rw [hn])
  let f := ZMod.lift n ⟨zmultiplesHom _ s,hz⟩
  have eq (m : ℤ) : f m = m • s := ZMod.lift_coe n ⟨zmultiplesHom _ s,hz⟩ m
  refine ⟨f,?_,by simpa using eq 1⟩
  have ker x (h : f x = 0) : x = 0 := by
    rw [← ZMod.intCast_zmod_cast x,eq] at h
    rw [← ZMod.intCast_zmod_cast x,ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [hn] using addOrderOf_dvd_iff_zsmul_eq_zero.mpr h
  exact fun i j e => sub_eq_zero.mp (ker _ (by rw [map_sub,e,sub_self]))

namespace Normal
variable (H : Normal a b u χ A)
include H

theorem consecutive (e : A = {t,t+s,t+s+s}) (hs : s ≠ 0) (hd : s+s ≠ 0) :
    4 ≤ addOrderOf s := by
  let : NeZero q := ⟨H.hq.ne'⟩
  have h := addOrderOf_pos s
  by_contra! lt
  have h0 := addOrderOf_nsmul_eq_zero s
  rcases show addOrderOf s = 1 ∨ addOrderOf s = 2 ∨ addOrderOf s = 3 by omega with h1|h2|h3
  · rw [h1,one_smul] at h0; contradiction
  · rw [h2,two_smul] at h0; contradiction
  rw [h3,show (3:ℕ) • s = s+s+s by abel] at h0
  apply hs
  apply H.period
  rw [e]
  intro x hx
  simp only [mem_insert,mem_singleton] at hx ⊢
  rcases hx with rfl|rfl|rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  left; rw [add_assoc,add_assoc,← add_assoc s,h0,add_zero]

theorem generated (e : A = {t,t+s,t+s+s}) {K : AddSubgroup (ZMod q)} (hs : s ∈ K) :
    t ∈ K ∧ ∀ x, χ x ∈ K := by
  have diff {x y} (hx : x ∈ A) (hy : y ∈ A) : x-y ∈ K := by
    obtain ⟨i,_,hi⟩ := mark_labels (e ▸ hx : x ∈ ({t,t+s,t+s+s} : Finset _))
    obtain ⟨j,_,hj⟩ := mark_labels (e ▸ hy : y ∈ ({t,t+s,t+s+s} : Finset _))
    rw [hi,hj,add_sub_add_left_eq_sub,← sub_smul]
    exact K.zsmul_mem hs _
  have edge {p} (he : p = a ∨ p = b) : side χ p ∈ K := by
    by_cases hp : side χ p = 0
    · rw [hp]; exact zero_mem _
    obtain ⟨x,_,_,hx,hx',_⟩ := H.repeat_edge he hp
    simpa using diff hx' hx
  have horiz (p : Point) : side χ p ∈ K := by
    rw [← H.frame.coords p,map_add,map_zsmul,map_zsmul]
    exact add_mem (K.zsmul_mem (edge (.inl rfl)) _) (K.zsmul_mem (edge (.inr rfl)) _)
  obtain ⟨hv,_,_,x,hx⟩ := H.values
  have all {z} (hz : z ∈ A) : z ∈ K := by simpa using add_mem (diff hz hv) (horiz (1,1))
  have ht := all (show t ∈ A by simp [e])
  have hp : χ (level 1 0) ∈ K := by
    have hh := all hx
    rw [level_mark,one_smul] at hh
    simpa using sub_mem hh (horiz x)
  refine ⟨ht,fun y => ?_⟩
  have ey : y = level (y 0) (y 1,y 2) := by funext i; fin_cases i <;> rfl
  rw [ey,level_mark]
  exact add_mem (K.zsmul_mem hp _) (horiz _)

theorem restrict (hn : 0 < n) {f : ZMod n →+ ZMod q} (hf : Function.Injective f)
    {B : Finset (ZMod n)} (e : A = B.image f) (h : ∀ x, χ x ∈ f.range) :
    ∃ ψ : XYZ →+ ZMod n, Normal a b u ψ B := by
  choose g hg using h
  let ψ : XYZ →+ ZMod n := AddMonoidHom.mk' g fun x y => hf (by rw [map_add,hg,hg,hg,map_add])
  have eq z : f (ψ z) = χ z := hg z
  have hc : B.card = A.card := by rw [e,card_image_of_injective _ hf]
  have hit z (hz : Global (columns a b) u z) : eval (ψ ∘ columns a b) z ∈ B := by
    have hh := H.hit _ hz
    rw [← eval_map,e,← eq] at hh
    rw [← eval_map]
    obtain ⟨x,hx,ex⟩ := mem_image.mp hh
    exact hf ex ▸ hx
  have avoid : 0 ∉ B := fun h => H.avoid (by rw [e,← map_zero f]; exact mem_image_of_mem f h)
  refine ⟨ψ,⟨⟨H.hv,H.hi,H.hn,H.hw,hn,by rw [hc]; exact H.weight,avoid,
    fun _ _ hw => hit _ hw.global_site,by rw [hc]; exact H.small⟩,hc.trans H.card,
    H.count,H.solid,hit⟩,H.frame⟩

theorem standard :
    ∃ n, 4 ≤ n ∧ n ≤ 6 ∧ ∃ (ψ : XYZ →+ ZMod n) (v : ZMod n),
      Normal a b u ψ {v,v+1,v+1+1} := by
  obtain ⟨s,hs,hd,t,e⟩ := H.progression
  have lo := H.consecutive e hs hd
  obtain ⟨f,hf,he⟩ := cyclic_step s rfl
  obtain ⟨⟨v,hv⟩,hh⟩ := H.generated e (K := f.range) ⟨1,he⟩
  have eq : A = ({v,v+1,v+1+1} : Finset _).image f := by
    simp only [image_insert,image_singleton,map_add,hv,he,e]
  obtain ⟨ψ,hψ⟩ := H.restrict (by omega) hf eq hh
  exact ⟨_,lo,H.short e,ψ,v,hψ⟩

end Normal

end UniformCount.Columns
