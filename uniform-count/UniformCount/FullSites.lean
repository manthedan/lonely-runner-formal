module

public import UniformCount.ThreeZero
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! At three allowed values the face budget rules out every discrepancy
between global sites of the compressed box and supported sites of the
original box. The compressed box has exactly seven columns. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J] {y : I → XYZ} {w : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

structure Full (y : I → XYZ) (w : I → ℝ) (c : I → ZMod q) (A : Finset (ZMod q))
    : Prop extends Tight y w c A where
  card : A.card = 3
  count : Fintype.card I = 7
  solid : Solid y y
  hit : ∀ z, Global y w z → eval c z ∈ A

theorem Full.mass (H : Full y w c A) : 6 < ∑ i, w i := by
  have hm := H.weight
  norm_num [H.card] at hm
  exact hm

theorem Few.full (H : Few y w c A) (hA : A.card = 3) :
    ∃ (J : Type) (_ : Fintype J) (v : J → XYZ) (u : J → ℝ) (d : J → ZMod q), Full v u d A := by
  classical
  obtain ⟨J,_,v,u,C,hm⟩ := H.compress
  choose b hb using C.lat
  let d j := eval c (b j)
  have mass : 6 < ∑ j, u j := by norm_num [hA] at hm; exact hm
  have hit z (h : Global v u z) : eval d z ∈ A := by
    obtain ⟨t,ht,hp,hv⟩ := h
    rw [← eval_comp hb] at hv
    rw [← eval_comp (y := c) (b := b) (v := d) (fun _ => rfl)]
    by_contra hz
    obtain ⟨_,_,_,_,D⟩ := C.conflict H (by linarith) ht hp hv hz
    have := D.small hm
    omega
  have len := sum_le_sum (s := univ) fun j _ => (C.wt j).2.le
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at len
  have h : 6 < Fintype.card J := by exact_mod_cast mass.trans_le len
  have := C.seven H
  refine ⟨J,_,v,u,d,⟨C.vertex,C.inj,C.ne H,C.wt,H.hq,hm,H.avoid,
    fun _ _ hw => hit _ hw.global_site,H.small⟩,hA,by omega,?_,hit⟩
  rintro x ⟨z,rfl⟩
  exact C.solid _ (C.lattice z)

theorem critical_three_of_full
    (done : ∀ {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}
      {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}, Full y w c A → False) :
    Critical 3 := by
  classical
  intro I _ y w hw hm q hq c A hA h0 ht _ _ _ hc _
  obtain ⟨E,u,a,_,hn,_,hv,hu,hm',_,htrap⟩ :=
    eight_failure (fun i => (hw i).1) hm (expensive_of_cost hm hc) ht
  have prev : Smaller 3 := smaller_of_critical 3 fun k hk hl => by
    rcases show k = 1 ∨ k = 2 by omega with rfl|rfl
    · exact critical_one
    exact critical_two
  have H : Tight (fun i : E => i.val) u a A :=
    ⟨hv,Subtype.val_injective,hn,hu,hq,by rwa [hA],h0,htrap,hA.symm ▸ prev⟩
  have F : Few (fun i : E => i.val) u a A := ⟨H,.inr hA,H.descends_three hA⟩
  obtain ⟨_,_,_,_,_,K⟩ := F.full hA
  exact done K

end UniformCount.Columns
