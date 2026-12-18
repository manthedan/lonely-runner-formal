module

public import UniformCount.BinaryMarks
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Reduction to the group of order three. Restrict to the span of the
sites before reducing coefficients. Saturation then prevents a nonzero
mark from becoming zero modulo three. -/

@[expose] public section
namespace UniformCount.Columns
open Finset SiteFrame

variable {I : Type} [Fintype I] {y : I → XYZ} {w t : I → ℝ} {z : I → ℤ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

namespace SiteFrame

def directions (y : I → XYZ) (w : I → ℝ) (x : XYZ) (v : Basis3) : AddSubgroup (I → ℤ) where
  carrier := {u | ∀ i, ¬Site y w (v i+x) → proj v i (eval y u) = 0}
  zero_mem' := by simp
  add_mem' := fun {u b} hu hb i hi => by rw [map_add,map_add,hu i hi,hb i hi,add_zero]
  neg_mem' := fun {u} hu i hi => by rw [map_neg,map_neg,hu i hi,neg_zero]

theorem Best.mem {v x} (hv : Best y w x v) (hm : 4 < ∑ i, w i)
    (hu : Witness y w t z) : z ∈ directions y w x v := by
  intro i hi
  have h1 : proj v i x = 0 := by_contra fun e => hi (hv.filled hm (i := i) e)
  have h2 : proj v i (eval y z-x) = 0 :=
    by_contra fun e => hi (hv.replace _ _ ⟨_,_,hu,rfl⟩ e).1
  rwa [map_sub,h1,sub_zero] at h2

def modThree (I : Type) : (I → ℤ) →+ (I → ZMod 3) where
  toFun z i := z i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def zeros (D : AddSubgroup (I → ℤ)) (c : I → ZMod q) : Submodule (ZMod 3) (I → ZMod 3) where
  carrier := {x | ∃ z ∈ D, eval c z = 0 ∧ modThree I z = x}
  zero_mem' := ⟨_,D.zero_mem,map_zero _,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,e,rfl⟩ ⟨v,hv,e',rfl⟩
    exact ⟨_,D.add_mem hu hv,by rw [map_add,e,e',add_zero],map_add ..⟩
  smul_mem' := by
    rintro a _ ⟨u,hu,e,rfl⟩
    exact ⟨_,D.nsmul_mem hu a.val,by rw [map_nsmul,e,smul_zero],
      by rw [map_nsmul,← Nat.cast_smul_eq_nsmul (R := ZMod 3),ZMod.natCast_zmod_val]⟩

theorem factor_three {D : AddSubgroup (I → ℤ)}
    (sat : ∀ g : I → ℤ, (3:ℤ) • g ∈ D → eval c ((3:ℤ) • g) = 0)
    (hd : z ∈ D) (hn : eval c z ≠ 0) : modThree I z ∉ zeros D c := by
  rintro ⟨u,hu,he,hy⟩
  have dv (i) : (3:ℤ) ∣ (z-u) i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((z-u) i) 3).mp (by
      simpa [modThree,sub_eq_zero,eq_comm] using congrFun hy i)
  choose g hg using dv
  have h : z-u = (3:ℤ) • g := by ext i; rw [hg i,Pi.smul_apply,zsmul_eq_mul,Int.cast_id]
  have hh := sat g (h ▸ D.sub_mem hd hu)
  rw [← h,map_sub,he,sub_zero] at hh
  exact hn hh

end SiteFrame


theorem Tight.reduce_three (H : Tight y w c A) (hA : A.card = 2) :
    ∃ d : I → ZMod 3, ∀ s u, Witness y w s u → eval d u ≠ 0 := by
  classical
  obtain ⟨t,z,ht,hp⟩ := H.interior
  obtain ⟨v,hv⟩ := best y w (eval y z)
  let D := SiteFrame.directions y w (eval y z) v
  obtain ⟨a,_,ha,he⟩ := H.order_three hA
  have marks {s u} (hu : Witness y w s u) : eval c u = a ∨ eval c u = -a := by
    simpa only [he,mem_insert,mem_singleton] using H.trap _ _ hu
  have zero {s u} (hu : Witness y w s u) : (3:ℤ) • eval c u = 0 := by
    rcases marks hu with h|h <;> simp only [h,smul_neg,ha,neg_zero]
  have sat (g : I → ℤ) (hg : (3:ℤ) • g ∈ D) : eval c ((3:ℤ) • g) = 0 := by
    have fill i (hn : proj v i (eval y g) ≠ 0) : Site y w (v i+eval y z) := by
      by_contra hh
      have h := hg i hh
      rw [map_zsmul,map_zsmul,zsmul_eq_mul,Int.cast_id] at h
      omega
    obtain ⟨b,e,hb⟩ := H.saturated ht hp hv g fill
    have rep (i) : ∃ u, eval y u = b i • v i ∧ (3:ℤ) • eval c u = 0 := by
      by_cases hi : b i = 0
      · exact ⟨0,by simp [hi],by simp⟩
      obtain ⟨s,u,hu,he⟩ := hb i hi
      exact ⟨b i • (u-z),by rw [map_zsmul,map_sub,he,add_sub_cancel_right],
        by rw [map_zsmul,map_sub,smul_comm,smul_sub,zero hu,zero ht,sub_zero,smul_zero]⟩
    choose u hy hc using rep
    have eq : eval y (∑ i, u i) = eval y g := by simp only [map_sum,hy,e]
    rw [map_zsmul,← H.descends_two hA _ _ eq,map_sum,smul_sum]
    exact sum_eq_zero fun i _ => hc i
  have hz : eval c z ≠ 0 := fun e => H.avoid (e ▸ H.trap _ _ ht)
  have hd : z ∈ D := hv.mem H.mass ht
  obtain ⟨L,hL,ker⟩ := Submodule.exists_le_ker_of_notMem (factor_three sat hd hz)
  let d (i) := L (Pi.single i 1)
  have ev (u) : eval d u = L (modThree I u) := by
    have e : modThree I u = ∑ i, u i • (Pi.single i 1 : I → ZMod 3) := by
      ext i
      simp [modThree,Finset.sum_apply,Pi.single_apply]
    rw [e,map_sum]
    exact sum_congr rfl fun i _ => (map_zsmul L _ _).symm
  refine ⟨d,fun s u hu hn => hL ?_⟩
  rw [ev] at hn
  have hdu : u ∈ D := hv.mem H.mass hu
  have alt : eval c z = eval c u ∨ eval c z = -eval c u := by
    rcases marks ht with h|h <;> rcases marks hu with h'|h' <;> simp [h,h']
  rcases alt with h|h
  · have eq : L (modThree I (z-u)) = 0 :=
      ker (show modThree I (z-u) ∈ zeros D c from ⟨_,D.sub_mem hd hdu,by rw [map_sub,h,sub_self],rfl⟩)
    simpa only [map_sub,hn,sub_zero] using eq
  have eq : L (modThree I (z+u)) = 0 :=
    ker (show modThree I (z+u) ∈ zeros D c from ⟨_,D.add_mem hd hdu,by rw [map_add,h,neg_add_cancel],rfl⟩)
  simpa only [map_add,hn,add_zero] using eq

end UniformCount.Columns
