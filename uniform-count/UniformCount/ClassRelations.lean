module

public import UniformCount.Allocation
public import UniformCount.Switching
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Linarith

/-! Groups §2, in any dimension. A finite generating family for the
integral kernel replaces the columns of I − UM. Its size bound depends
only on the column list, even when the ambient finite group varies. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Switch

variable {I P G Λ : Type} [Fintype I] [DecidableEq P] [AddCommGroup G] [AddCommGroup Λ]

def eval (y : I → Λ) : (I → ℤ) →+ Λ where
  toFun z := ∑ i, z i • y i
  map_zero' := by simp
  map_add' := by intros; simp [add_smul,sum_add_distrib]

theorem eval_map {V : Type} [AddCommGroup V] (φ : G →+ V) (a : I → G) (z : I → ℤ) :
    φ (eval a z) = eval (φ ∘ a) z := by simp [eval,map_sum]

def weight (z : I → ℤ) := ∑ i, (z i).natAbs

def Balanced (S : Finset P) (l : P → Λ) (R : ℕ) (e : Switch P) :=
  e.used ⊆ S ∧ e.used.card ≤ R ∧ Disjoint e.left e.right ∧ delta l e = 0

theorem generators (y : I → Λ) :
    ∃ R : ℕ, 2 ≤ R ∧ ∀ (G : Type) [AddCommGroup G] (g : I → G),
      (∀ z, eval y z = 0 → weight z ≤ R → eval g z = 0) →
      ∃ f : (eval y).range →+ G, ∀ i, ∃ h : y i ∈ (eval y).range, f ⟨y i,h⟩ = g i := by
  classical
  obtain ⟨T,hT⟩ := IsNoetherian.noetherian (eval y).ker.toIntSubmodule
  have hker : AddSubgroup.closure (↑T : Set (I → ℤ)) = (eval y).ker := by
    rw [← Submodule.span_int_eq_addSubgroupClosure,hT]; rfl
  refine ⟨2+T.sup weight,by omega,?_⟩
  intro G _ g hg
  have hle : (eval y).ker ≤ (eval g).ker := by
    rw [← hker]
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    have h : z ∈ (eval y).ker := hker ▸ AddSubgroup.subset_closure hz
    exact hg z h ((le_sup (f := weight) (show z ∈ T from hz)).trans (Nat.le_add_left ..))
  let u := (eval y).rangeRestrict
  have hu : u.ker ≤ (eval g).ker :=
    fun _ hz => hle (AddMonoidHom.mem_ker.mpr (congrArg Subtype.val (AddMonoidHom.mem_ker.mp hz)))
  let f := u.liftOfSurjective (eval y).rangeRestrict_surjective ⟨eval g,hu⟩
  refine ⟨f,fun i => ?_⟩
  let z : I → ℤ := Pi.single i (1 : ℤ)
  have hy : eval y z = y i := by simp [eval,z,Pi.single_apply,ite_smul]
  have hv : eval g z = g i := by simp [eval,z,Pi.single_apply,ite_smul]
  refine ⟨⟨z,hy⟩,?_⟩
  rw [show (⟨y i,⟨z,hy⟩⟩ : (eval y).range) = u z from Subtype.ext hy.symm]
  exact (AddMonoidHom.liftOfRightInverse_comp_apply ..).trans hv

theorem realize_relation (C : I → Finset P) (hd : Pairwise (Function.onFun Disjoint C))
    (z : I → ℤ) (hs : ∀ i, (z i).natAbs ≤ (C i).card) :
    ∃ e : Switch P, e.used ⊆ univ.biUnion C ∧ e.used.card = weight z ∧
      Disjoint e.left e.right ∧
      ∀ {W : Type} [AddCommGroup W] (v : P → W) (c : I → W),
        (∀ i, ∀ p ∈ C i, v p = c i) → delta v e = eval c z := by
  let d (b : Bool) (i : I) := if b then (z i).toNat else (-z i).toNat
  obtain ⟨E,hdis,hsub,_,he⟩ := allocate C hd d (fun i => by
    simpa [Fintype.sum_bool,d,Int.toNat_add_toNat_neg_eq_natAbs] using hs i)
  have hd' : Disjoint (E false) (E true) := hdis (by decide : false ≠ true)
  refine ⟨⟨E false,E true⟩,union_subset (hsub _) (hsub _),?_,hd',?_⟩
  · have hc (b) : (E b).card = ∑ i, d b i := by
      have := he (fun _ => (1:ℤ)) (fun _ => 1) (by simp) b
      simp at this; exact_mod_cast this
    rw [used,card_union_of_disjoint hd',hc,hc,add_comm,← sum_add_distrib]
    simp [weight,d,Int.toNat_add_toNat_neg_eq_natAbs]
  intro W _ v c hv
  simp only [delta,he v c hv,eval,AddMonoidHom.coe_mk,ZeroHom.coe_mk,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← natCast_zsmul,← natCast_zsmul,← sub_smul]
  simp [d]

/-- Every map killing the available exchanges factors through the generated
lattice. The conclusion applies to the quotient by their actual span. -/
theorem factor (y : I → Λ) :
    ∃ R : ℕ, 2 ≤ R ∧ ∀ (P G : Type) [DecidableEq P] [AddCommGroup G]
      (S : Finset P) (tag : P → I) (a : P → G) [DecidableEq I],
      (∀ i, R ≤ (S.filter fun p => tag p = i).card) →
      (∀ e, Balanced S (y ∘ tag) R e → delta a e = 0) →
      ∃ f : (eval y).range →+ G, ∀ p ∈ S, ∃ h : y (tag p) ∈ (eval y).range,
        f ⟨y (tag p),h⟩ = a p := by
  obtain ⟨R,hR,gen⟩ := generators y
  refine ⟨R,hR,?_⟩
  intro P G _ _ S tag a _ hs ha
  let C (i) := S.filter fun p => tag p = i
  have hd : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    exact disjoint_left.mpr fun p hp hq =>
      hij ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  have hp (i) : (C i).Nonempty := card_pos.mp (lt_of_lt_of_le (by omega : 0 < R) (hs i))
  choose p hp' using fun i => (hp i : ∃ x, x ∈ C i)
  let g := a ∘ p
  have hg (i) (x) (hx : x ∈ C i) : a x = g i := by
    by_cases he : x = p i
    · rw [he]; rfl
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    obtain ⟨hp,ht'⟩ := mem_filter.mp (hp' i)
    have hb : Balanced S (y ∘ tag) R ⟨{p i},{x}⟩ := by
      refine ⟨union_subset (singleton_subset_iff.mpr hp) (singleton_subset_iff.mpr hx),
        (card_union_le ..).trans (by simpa using hR),by simp [Ne.symm he],?_⟩
      simp [delta,ht,ht']
    simpa [delta,g,sub_eq_zero] using ha _ hb
  obtain ⟨f,hf⟩ := gen G g (by
    intro z hz hw
    obtain ⟨e,hsub,hcard,hdis,he⟩ := realize_relation C hd z (fun i =>
      (single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (hw.trans (hs i)))
    rw [← he a g hg]
    exact ha e ⟨hsub.trans (biUnion_subset.mpr (fun _ _ => filter_subset ..)),hcard.le.trans hw,
      hdis,(he _ y (fun i x hx => congrArg y (mem_filter.mp hx).2)).trans hz⟩)
  refine ⟨f,fun x hx => ?_⟩
  obtain ⟨h,he⟩ := hf (tag x)
  exact ⟨h,he.trans (hg _ x (mem_filter.mpr ⟨hx,rfl⟩)).symm⟩

end UniformCount.Columns
