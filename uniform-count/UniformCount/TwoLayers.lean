module

public import UniformCount.LayerBasis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Put the seven columns in coordinates. The lower edges are the
standard horizontal basis. The four upper vertices have height one
and form a unimodular parallelogram. -/

@[expose] public section
namespace UniformCount.Columns
open Finset SiteFrame
open Planar (Point)

def level (n : ℤ) (x : Point) : XYZ := ![n,x.1,x.2]

def columns (a b : Point) : Fin 7 → XYZ :=
  ![level 0 (1,0),level 0 (0,1),level 0 (1,1),
    level 1 0,level 1 a,level 1 b,level 1 (a+b)]

theorem eval_level (p x y : XYZ) (n : ℤ) (a : Point) :
    eval ![p,x,y] (level n a) = n • p+combine x y a := by
  change (∑ i, level n a i • ![p,x,y] i) = _
  rw [Fin.sum_univ_three,add_assoc]; rfl

theorem layer_change {M : AddSubgroup XYZ} {V : Finset XYZ} {W : Width M V}
    {p x y s t : XYZ} (H : Bare M V) (P : Patch W 0 0 x y p) (Q : Patch W W.D p s t 0) :
    ∃ a b, |Center.det a b| = 1 ∧ combine x y a = s-p ∧ combine x y b = t-p := by
  have hd : triple x y p ≠ 0 := by simpa using P.ne H
  have hp := (W.mem_layer.mp Q.base)
  have one (z) (hz : z ∈ W.layer W.D) : ∃ a, combine x y a = z-p := by
    obtain ⟨m,n,e⟩ := P.generate H (sub_mem (H.mem _ (W.mem_layer.mp hz).1) (H.mem _ hp.1))
      (by rw [map_sub,(W.mem_layer.mp hz).2,hp.2,sub_self])
    exact ⟨(m,n),by simpa [combine_val] using e.symm⟩
  obtain ⟨a,ha⟩ := one s Q.side
  obtain ⟨b,hb⟩ := one t Q.other
  have hx := W.mem_layer.mp P.side
  have hy := W.mem_layer.mp P.other
  refine ⟨a,b,unimodular ?_,ha,hb⟩
  intro r
  have hm : combine x y r ∈ M := add_mem (M.zsmul_mem (H.mem _ hx.1) r.1)
    (M.zsmul_mem (H.mem _ hy.1) r.2)
  obtain ⟨i,j,eq⟩ := Q.generate H hm (by rw [combine_val,map_add,map_zsmul,map_zsmul,hx.2,hy.2]; simp)
  exact ⟨i,j,combine_inj hd (by rw [map_add,map_zsmul,map_zsmul,ha,hb,eq])⟩

theorem layer_shape {M : AddSubgroup XYZ} {V : Finset XYZ} (W : Width M V)
    (H : Bare M V) (hc : V.card = 8) (h0 : 0 ∈ V) :
    ∃ (a b : Point) (B : Basis3), Center.Frame a b ∧ det B ≠ 0 ∧ (∀ i, B i ∈ M) ∧
      ∀ z ∈ V, z ≠ 0 → ∃ i, eval B (columns a b i) = z := by
  obtain ⟨p,hp,eh⟩ := W.top
  obtain ⟨h1,h2⟩ := W.sizes H hc
  obtain ⟨x,y,P,e⟩ := W.patch H h1 ((W.mem_layer).mpr ⟨h0,map_zero _⟩) hp (eh ▸ W.pos.ne')
  obtain ⟨s,t,Q,f⟩ := W.patch H h2 ((W.mem_layer).mpr ⟨hp,eh⟩) h0 (by rw [map_zero]; exact W.pos.ne)
  obtain ⟨a,b,h,ha,hb⟩ := layer_change H P Q
  have hd : det ![p,x,y] ≠ 0 := by
    have hn : triple x y p ≠ 0 := by simpa using P.ne H
    change triple p x y ≠ 0
    rw [triple_formula]; rw [triple_formula] at hn; intro hh; apply hn; linarith
  have mem (i) : ![p,x,y] i ∈ M := by
    fin_cases i
    · exact H.mem _ hp
    · exact H.mem _ (W.mem_layer.mp P.side).1
    exact H.mem _ (W.mem_layer.mp P.other).1
  have upper : W.layer W.D = {p,p+combine x y a,p+combine x y b,p+combine x y (a+b)} := by
    rw [f,map_add,ha,hb,add_sub_cancel,add_sub_cancel]
    congr 3
    abel_nf
  obtain ⟨u,v,hu,ev⟩ : ∃ u v, Center.Frame u v ∧
      W.layer W.D = {p,p+combine x y u,p+combine x y v,p+combine x y (u+v)} := by
    rcases (abs_eq one_pos.le).mp h with h|h
    · exact ⟨a,b,h,upper⟩
    refine ⟨b,a,?_,by rw [upper,add_comm b,insert_comm (p+combine x y a)]⟩
    unfold Center.Frame Center.det; unfold Center.det at h; linarith
  refine ⟨u,v,_,hu,hd,mem,fun z hz hn => ?_⟩
  rcases W.levels _ hz with l|l
  · have h := W.mem_layer.mpr ⟨hz,l⟩
    rw [e,sub_zero] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with h|rfl|rfl|rfl
    · exact (hn h).elim
    · exact ⟨0,by rw [show columns u v 0 = level 0 (1,0) from rfl,eval_level]; simp [combine_val]⟩
    · exact ⟨1,by rw [show columns u v 1 = level 0 (0,1) from rfl,eval_level]; simp [combine_val]⟩
    exact ⟨2,by rw [show columns u v 2 = level 0 (1,1) from rfl,eval_level]; simp [combine_val]⟩
  have h := W.mem_layer.mpr ⟨hz,l⟩
  rw [ev] at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨3,by rw [show columns u v 3 = level 1 0 from rfl,eval_level]; simp⟩
  · exact ⟨4,by rw [show columns u v 4 = level 1 u from rfl,eval_level,one_smul]⟩
  · exact ⟨5,by rw [show columns u v 5 = level 1 v from rfl,eval_level,one_smul]⟩
  exact ⟨6,by rw [show columns u v 6 = level 1 (u+v) from rfl,eval_level,one_smul]⟩

end UniformCount.Columns
