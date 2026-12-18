module

public import UniformCount.IntegralReflection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! An integral label respecting the reflection equations is determined
by its values on a minimal frame. Parity halves any nonzero discrepancy. -/

@[expose] public section
namespace UniformCount.Columns
open Finset SiteFrame

variable {I : Type} [Fintype I] {y : I → XYZ} {w t : I → ℝ} {z : I → ℤ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

namespace SiteFrame

def Preserves (y : I → XYZ) (w : I → ℝ) (f : XYZ → ℤ) :=
  ∀ (x : Fin 4 → XYZ), (∀ i, Site y w (x i)) → ∀ (i : Fin 4) (a : XYZ), Site y w a →
    ∑ j, x j = a+a+(x i+x i) → ∑ j, f (x j) = f a+f a+(f (x i)+f (x i))

variable {v : Basis3} {f : XYZ → ℤ} {x : XYZ}

/-- Each odd coefficient contributes the corresponding site.
Even coefficients contribute the base instead. -/
theorem complete_four (ht : Witness y w t z)
    (hb : ∃ b : Fin 3 → ℤ, (∑ i, b i • v i) = x-eval y z ∧
      ∀ i, b i ≠ 0 → Site y w (v i+eval y z))
    (hx : Site y w x) (h0 : f (eval y z) = 0)
    (hv : ∀ i, Site y w (v i+eval y z) → f (v i+eval y z) = 0) :
    ∃ (X : Fin 4 → XYZ) (g : I → ℤ), (∀ i, Site y w (X i)) ∧
      (∑ i, X i) = eval y g+eval y g ∧ X 0 = x ∧ ∀ i : Fin 3, f (X i.succ) = 0 := by
  obtain ⟨b,e,hs⟩ := hb
  have rep (i : Fin 3) : ∃ (a : XYZ) (u : I → ℤ), Site y w a ∧ f a = 0 ∧
      b i • v i+a = eval y z+(eval y u+eval y u) := by
    by_cases he : b i % 2 = 0
    · by_cases hn : b i = 0
      · exact ⟨_,0,⟨_,_,ht,rfl⟩,h0,by simp [hn]⟩
      obtain ⟨s,d,hd,he'⟩ := hs i hn
      refine ⟨_,(b i/2) • (d-z),⟨_,_,ht,rfl⟩,h0,?_⟩
      rw [map_zsmul,map_sub,he',add_sub_cancel_right,← add_smul,show b i/2+b i/2 = b i by omega,add_comm]
    have hi := hs i (by omega)
    obtain ⟨s,d,hd,he'⟩ := hs i (by omega)
    refine ⟨_,((b i+1)/2) • (d-z),hi,hv i hi,?_⟩
    rw [map_zsmul,map_sub,he',add_sub_cancel_right,← add_smul,
      show (b i+1)/2+(b i+1)/2 = b i+1 by omega,add_smul,one_smul]
    abel
  choose X u hu hf he using rep
  refine ⟨Fin.cons x X,z+z+∑ i, u i,?_,?_,rfl,fun i => by simpa using hf i⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => simpa using hu i
  have eq := sum_congr (s₁ := univ) rfl fun i _ => he i
  rw [sum_add_distrib,e,sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin] at eq
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,map_add,map_sum] at eq ⊢
  linear_combination (norm := abel) eq

end SiteFrame


theorem Tight.label_zero (H : Tight y w c A) (ht : Witness y w t z) (hp : ∀ m, 0 < t m)
    {v} (hv : Best y w (eval y z) v) {f : XYZ → ℤ} (hf : Preserves y w f)
    (h0 : f (eval y z) = 0) (hs : ∀ i, Site y w (v i+eval y z) → f (v i+eval y z) = 0) :
    ∀ x, Site y w x → f x = 0 := by
  classical
  by_contra! bad
  obtain ⟨x,hx,hn⟩ := bad
  have h : ∃ n, ∃ x, Site y w x ∧ f x ≠ 0 ∧ (f x).natAbs = n := ⟨_,x,hx,hn,rfl⟩
  obtain ⟨a,ha,hn,he⟩ := Nat.find_spec h
  obtain ⟨u,b,hu,hb⟩ := ha
  have site : Site y w a := ⟨_,_,hu,hb⟩
  have eq : eval y (b-z) = a-eval y z := by rw [map_sub,hb]
  have hc := H.saturated ht hp hv (b-z) (fun i hi =>
    (hv.replace _ _ site (by rwa [← eq])).1)
  rw [eq] at hc
  obtain ⟨X,g,hX,hg,hZ,hF⟩ := complete_four ht hc site h0 hs
  obtain ⟨i,hi⟩ := H.half_four hX hg
  have hh := hf X hX i _ hi (by rw [hg]; abel)
  rw [Fin.sum_univ_succ,hZ,sum_eq_zero (fun j _ => hF j),add_zero] at hh
  have val : f (X i) = f a ∨ f (X i) = 0 := by
    cases i using Fin.cases with
    | zero => exact Or.inl (congrArg f hZ)
    | succ j => exact Or.inr (hF j)
  have hl := Nat.find_min' h (m := (f (eval y g-X i)).natAbs) ⟨_,hi,by omega,rfl⟩
  omega

namespace SiteFrame

def form (v : Basis3) (l : Fin 3 → ℤ) : XYZ →+ ℤ where
  toFun x := ∑ i, l i * proj v i x
  map_zero' := by simp
  map_add' x y := by simp [mul_add,sum_add_distrib]

theorem form_basis (v : Basis3) (l : Fin 3 → ℤ) (i : Fin 3) :
    form v l (v i) = det v * l i := by
  change (∑ j, l j * proj v j (v i)) = _
  simp [proj_basis,mul_ite,mul_comm]

theorem Preserves.residual {f : XYZ → ℤ} (h : Preserves y w f) (D d : ℤ) (L : XYZ →+ ℤ) :
    Preserves y w (fun x => D*f x - L x - d) := by
  intro X hx i a ha e
  simp only [sum_sub_distrib,← mul_sum,h X hx i a ha e,← map_sum,e,map_add,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end SiteFrame

theorem Tight.lift_label (H : Tight y w c A) (ht : Witness y w t z) (hp : ∀ m, 0 < t m)
    {f : XYZ → ℤ} (hf : Preserves y w f) :
    ∃ (L : XYZ →+ ℤ) (D d : ℤ), D ≠ 0 ∧ ∀ x, Site y w x → D*f x = L x+d := by
  obtain ⟨v,hv⟩ := best y w (eval y z)
  let l (i) := f (v i+eval y z)-f (eval y z)
  let L := form v l
  let d := det v * f (eval y z)-L (eval y z)
  refine ⟨L,det v,d,hv.ne,fun x hx => ?_⟩
  have hz := H.label_zero ht hp hv (hf.residual (det v) d L)
    (sub_self _) (fun i _ => by
      dsimp only [d,L]
      rw [map_add,form_basis]
      unfold l
      ring) x hx
  linarith

end UniformCount.Columns
