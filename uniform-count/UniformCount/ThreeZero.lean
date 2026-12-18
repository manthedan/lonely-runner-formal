module

public import UniformCount.AlignedZero
public import UniformCount.PrimeFace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A prime-order hit in the compressed lattice suffices for three
marks. A hit missed by the support condition would force a forbidden
zero diagonal on a face. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J] {y : I → XYZ} {w : I → ℝ}
  {v : J → XYZ} {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

def Global (y : I → XYZ) (w : I → ℝ) (z : I → ℤ) : Prop :=
  ∃ t, Under w t ∧ 0 < ∑ i, t i ∧ Realizes y t (eval y z)

theorem Witness.global_site {t z} (h : Witness y w t z) : Global y w z :=
  ⟨t,fun i => ⟨(h.1 i).1,(h.1 i).2.1⟩,h.2.1,fun i => (h.1 i).1,h.2.2⟩

theorem prime_global (hp : q.Prime) (hw : ∀ i, 0 < w i)
    (h0 : 0 ∉ A) (hm : 3+(A.card:ℝ) < ∑ i, w i) (y : I → XYZ) (c : I → ZMod q) :
    ∃ z, Global y w z ∧ eval c z ∉ A := by
  obtain ⟨k,u,z,hu,hm,he,hz⟩ := prime_lattice_site hp y w hw c A h0 (by simpa using hm)
  let n := q^k
  have hn : 0 < (n:ℝ) := by exact_mod_cast pow_pos hp.pos k
  let t (i) := (u i:ℝ)/n
  have ht (i) : 0 ≤ t i ∧ t i < w i :=
    ⟨div_nonneg (by positivity) hn.le,(div_lt_iff₀ hn).mpr (by rw [mul_comm]; exact hu i)⟩
  have hpos : 0 < ∑ i, t i := by
    unfold t; rw [← sum_div,← Nat.cast_sum]; exact div_pos (Nat.cast_pos.mpr hm) hn
  have eq (l) : ∑ i, t i*y i l = (eval y z l:ℝ) := by
    have e := congrFun he l
    rw [eval_apply,Pi.smul_apply,nsmul_eq_mul] at e
    have h' : ∑ i, (u i:ℝ)*y i l = (n:ℝ)*eval y z l := by unfold n; exact_mod_cast e
    simp only [t,div_mul_eq_mul_div,← sum_div,h']
    field_simp
  exact ⟨z,⟨t,fun i => ⟨(ht i).1,fun _ => (ht i).2⟩,hpos,fun i => (ht i).1,eq⟩,hz⟩

theorem eval_comp {G : Type} [AddCommGroup G] {y : I → G} {v : J → G}
    {b : J → I → ℤ} (hb : ∀ j, eval y (b j) = v j) (z : J → ℤ) :
    eval y (eval b z) = eval v z := by
  change eval y (∑ j, z j • b j) = _
  simp only [map_sum,map_zsmul,hb]
  rfl

theorem Few.three_zero {c : I → ZMod 3} {A : Finset (ZMod 3)} (H : Few y w c A)
    (hA : ∀ x, x ∉ A → x = 0) : False := by
  classical
  obtain ⟨J,_,v,u,C,hm⟩ := H.compress
  choose b hb using C.lat
  let d j := eval c (b j)
  obtain ⟨z,⟨t,ht,hp,hv⟩,hz⟩ := prime_global (by decide) (fun j => (C.wt j).1) H.avoid hm v d
  rw [← eval_comp hb] at hv
  rw [← eval_comp (y := c) (b := b) (v := d) (fun _ => rfl)] at hz
  obtain ⟨_,_,_,_,D⟩ := C.conflict H (by linarith [Nat.cast_nonneg (α := ℝ) A.card]) ht hp hv hz
  exact D.no_zero (hA _ hz)

theorem critical_two : Critical 2 := by
  classical
  intro I _ y w hw hm q hq c A hA h0 ht _ _ _ hc _
  obtain ⟨E,u,a,_,hn,_,hv,hu,hm',_,htrap⟩ :=
    eight_failure (fun i => (hw i).1) hm (expensive_of_cost hm hc) ht
  have prev : Smaller 2 := smaller_of_critical 2 fun k hk hl => by
    rw [show k = 1 by omega]; exact critical_one
  have H : Tight (fun i : E => i.val) u a A :=
    ⟨hv,Subtype.val_injective,hn,hu,hq,by rwa [hA],h0,htrap,hA.symm ▸ prev⟩
  obtain ⟨d,hd⟩ := H.reduce_three hA
  let B : Finset (ZMod 3) := univ.erase 0
  have hB : B.card = 2 := by simp [B,ZMod.card]
  have K : Tight (fun i : E => i.val) u d B :=
    ⟨hv,Subtype.val_injective,hn,hu,by decide,by rwa [hB],by simp [B],
      fun t z hz => mem_erase.mpr ⟨hd t z hz,mem_univ _⟩,hB.symm ▸ prev⟩
  have F : Few (fun i : E => i.val) u d B := ⟨K,.inl hB,K.descends_two hB⟩
  exact F.three_zero (by simp [B])

end UniformCount.Columns
