module

public import UniformCount.TwoLayers
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Change the lattice basis and enumerate the seven columns. The
character, the global trap and the vertex property all transfer. -/

@[expose] public section
namespace UniformCount.Columns
open Finset SiteFrame
open Planar (Point)

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

structure Normal (a b : Point) (u : Fin 7 → ℝ) (χ : XYZ →+ ZMod q) (A : Finset (ZMod q))
    : Prop extends Full (columns a b) u (χ ∘ columns a b) A where
  frame : Center.Frame a b

theorem eval_inj {B : Basis3} (hd : det B ≠ 0) : Function.Injective (eval B) := by
  intro x y he
  have h i (z : XYZ) : proj B i (eval B z) = z i*det B := by
    change proj B i (∑ j, z j • B j) = _
    simp only [map_sum,map_zsmul,proj_basis,smul_ite,smul_zero,sum_ite_eq,mem_univ,ite_true]
    rfl
  funext i
  apply mul_right_cancel₀ hd
  rw [← h,← h,he]

theorem Realizes.back {v : Fin 7 → XYZ} {B : Basis3} {e : I ≃ Fin 7} {t : Fin 7 → ℝ} {x}
    (ht : Realizes v t x) (he : ∀ i, eval B (v (e i)) = y i) :
    Realizes y (t ∘ e) (eval B x) := by
  refine ⟨fun i => ht.1 _,fun l => ?_⟩
  simp only [Function.comp_apply,← he,eval_apply,Int.cast_sum,Int.cast_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← ht.2 j,sum_mul,← e.sum_comp]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc]

theorem Full.normal (H : Full y w c A) :
    ∃ a b u χ, Normal a b u χ A := by
  classical
  obtain ⟨W⟩ := H.width
  obtain ⟨a,b,B,f,hd,hm,hv⟩ := layer_shape W H.bare H.eight (by simp)
  let v := columns a b
  choose l hl using fun i => hv (y i) (mem_corners.mpr (.inr ⟨i,rfl⟩)) (H.hn i)
  have hin : Function.Injective l := by
    intro i j e
    exact H.hi (by rw [← hl i,← hl j,e])
  let e := Equiv.ofBijective l ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hin,by rw [H.count,Fintype.card_fin]⟩)
  have he i : eval B (v (e i)) = y i := hl i
  let u := w ∘ e.symm
  have hu i : u (e i) = w i := by simp [u]
  choose d hd' using hm
  let χ := (eval c).comp (eval d)
  have hi : Function.Injective v := by
    intro i j h
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact congrArg e (H.hi (by rw [← he i,← he j,h]))
  have hn j : v j ≠ 0 := by
    obtain ⟨i,rfl⟩ := e.surjective j
    exact fun h => H.hn _ (by rw [← he i,h,map_zero])
  have hit z (h : Global v u z) : eval (χ ∘ v) z ∈ A := by
    obtain ⟨t,ht,hp,hx⟩ := h
    rw [← eval_map]
    apply H.hit (eval d (eval v z))
    refine ⟨t ∘ e,fun i => ⟨(ht _).1,fun hn => ((ht _).2 hn).trans_eq (hu i)⟩,?_,?_⟩
    · exact (e.sum_comp t).symm ▸ hp
    rw [eval_comp hd']; exact hx.back he
  have sol : Solid v v := by
    intro x hx t ht hs j hp
    obtain ⟨i,rfl⟩ := e.surjective j
    apply eval_inj hd
    rw [he]
    exact H.solid _ ⟨eval d x,eval_comp hd' x⟩ _ (ht.back he)
      (by simpa only [Function.comp_apply,e.sum_comp] using hs) i hp
  have vert : Vertex v := by
    rintro x ⟨z,_,rfl,_⟩ t ht hs eq
    exact sol _ ⟨z,rfl⟩ _ ⟨ht,eq⟩ hs
  have mass : 3+(A.card:ℝ) < ∑ i, u i := by rw [← e.sum_comp u]; simpa [hu] using H.weight
  exact ⟨a,b,u,χ,⟨⟨vert,hi,hn,fun j => H.hw _,H.hq,mass,H.avoid,
    fun _ _ h => hit _ h.global_site,H.small⟩,H.card,Fintype.card_fin _,sol,hit⟩,f⟩

end UniformCount.Columns
