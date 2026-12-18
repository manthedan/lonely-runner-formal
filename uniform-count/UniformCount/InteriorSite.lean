module

public import UniformCount.FaceMoment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! At least one supported site admits positive counts everywhere.
With just one allowed mark, every integral relation preserves it. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

variable {w t u : I → ℝ} {z b : I → ℤ} {q : ℕ} {c : I → ZMod q}
  {A : Finset (ZMod q)} {S T : Finset I}

namespace Tight
variable (H : Tight y w c A) {F G K v : I → ℝ} {d : I → ℤ}
include H

theorem shared [DecidableEq I] (bad : ∀ s g, Witness y w s g → ∃ i, s i ≤ 0)
    (hne : eval y z ≠ eval y b) (h : Edge y w t z F) (h' : Edge y w u b G)
    {r} (hd : Diagonal y i j k r)
    (hs : ∀ l, (F l = 0 ↔ l ∈ ({i,j,k} : Finset I)) ∧ (F l = 0 ↔ 0 < t l)) :
    G i = 0 ∨ G j = 0 := by
  obtain ⟨l,hl,hl'⟩ := H.overlap bad h.wit h'.wit hne
  have he := (h'.cut.at_zero h'.wit).mp h'.zero _ hl'
  have hh := (hs l).1.mp ((hs l).2.mpr hl)
  simp only [mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl
  · exact Or.inl he
  · exact Or.inr he
  right
  obtain ⟨_,_,_,hr,_,e⟩ := hd
  rw [h'.cut.law.coords e] at he
  linarith [mul_nonneg hr.le (h'.cut.pos i),h'.cut.pos j]

theorem interior : ∃ t z, Witness y w t z ∧ ∀ i, 0 < t i := by
  classical
  by_contra! bad
  have edge (t z) (ht : Witness y w t z) : ∃ F, Edge y w t z F := by
    have ho : ¬OpenCounts y w t := by
      rintro ⟨u,hu,he⟩
      obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero ht.2.1.ne'
      obtain ⟨j,hj⟩ := bad u z ⟨fun i => ⟨(hu i).1.le,fun _ => (hu i).2,
        fun e => ((hu i).1.ne' e).elim⟩,sum_pos (fun i _ => (hu i).1) ⟨i,mem_univ _⟩,
        fun l => (he l).trans (ht.2.2 l)⟩
      exact hj.not_gt (hu j).1
    obtain ⟨F,hf,hh⟩ := separate_edge (fun m => (H.hw m).1) (ht.lift (fun m => (H.hw m).1)).1 ho
    exact ⟨F,ht,hf,hh⟩
  obtain ⟨t,z,ht,_⟩ := polynomial_witness y w 1 (by simp) (by simp; linarith [H.mass])
  obtain ⟨F,h⟩ := edge _ _ ht
  obtain ⟨i,j,k,r,hd,hs⟩ := H.edge_shape h
  have fi := (hs i).1.mpr (by simp)
  have fj := (hs j).1.mpr (by simp)
  have avoid (m) (hm : F m = 0) :
      ∃ u b G, Edge y w u b G ∧ eval y z ≠ eval y b ∧ G m ≠ 0 := by
    obtain ⟨a,ha⟩ := H.nonempty
    obtain ⟨u,b,hu,h0,_⟩ := H.remove m a ha
    obtain ⟨G,h'⟩ := edge _ _ hu
    obtain ⟨_,_,_,_,_,hg⟩ := H.edge_shape h'
    refine ⟨_,_,_,h',fun e => ?_,fun he => ((hg m).2.mp he).ne' h0⟩
    have he := (H.edge_value h' ht).mpr e.symm
    exact ((hg m).2.mp ((h'.cut.at_zero ht).mp he m ((hs m).2.mp hm))).ne' h0
  obtain ⟨u,b,G,h',hb,gi⟩ := avoid _ fi
  obtain ⟨v,d,K,h'',hd',kj⟩ := avoid _ fj
  have gj := (H.shared bad hb h h' hd hs).resolve_left gi
  have ki := (H.shared bad hd' h h'' hd hs).resolve_right kj
  have ne : eval y b ≠ eval y d := by
    intro e
    obtain ⟨_,_,_,_,_,hg⟩ := H.edge_shape h'
    exact kj ((h''.cut.at_zero h'.wit).mp ((H.edge_value h'' h'.wit).mpr e.symm) j ((hg j).2.mp gj))
  obtain ⟨s,g,hg,h1,h2,h3⟩ := H.fourth_site h h' h'' hb hd' ne
  obtain ⟨L,hl⟩ := edge _ _ hg
  rcases H.shared bad h1 h hl hd hs with hi|hj
  · exact H.edge_ray h h'' hl hd' h1 h3 fi ki hi
  exact H.edge_ray h h' hl hb h1 h2 fj gj hj

end Tight

theorem Single.descends {a : ZMod q} (H : Single y w c a) (e : eval y z = eval y b) : eval c z = eval c b := by
  obtain ⟨t,d,ht,hp⟩ := H.interior
  have hh := H.mark (t := t) (z := d+(z-b)) ⟨fun i => ⟨(ht.1 i).1,(ht.1 i).2.1,
    fun he => ((hp i).ne' he).elim⟩,ht.2.1,by simp [map_add,map_sub,e,ht.2.2]⟩
  rw [map_add,map_sub,H.mark ht] at hh
  exact sub_eq_zero.mp (add_left_cancel (hh.trans (add_zero _).symm))

end UniformCount.Columns
