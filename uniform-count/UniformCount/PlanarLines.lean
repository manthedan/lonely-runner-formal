module

public import UniformCount.PlanarModel
public import UniformCount.PlaneLimits
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Full cosets and the line estimate in the moving lattice. In each
chart a vector zero from the vertical columns gives a vertical site. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Row

theorem full_colors {G V : Type} [AddCommGroup G] [AddCommGroup V] [Finite G]
    (Q : G →+ V) (A : Finset G) (h0 : 0 ∉ A) :
    ∃ C : Finset V, 0 ∉ C ∧ C.card * Nat.card Q.ker ≤ A.card ∧
      ∀ x ∈ Q.range, (∀ b, x = Q b → b ∈ A) → x ∈ C := by
  classical
  let C := (A.image Q).filter fun x => ∀ b, x = Q b → b ∈ A
  have rep (x : C) : ∃ b, Q b = x.val := by
    obtain ⟨b,_,h⟩ := mem_image.mp (mem_filter.mp x.property).1
    exact ⟨b,h⟩
  choose r hr using rep
  have eq (x : C) (v : Q.ker) : Q (r x + v.val) = x.val := by
    rw [map_add,hr,AddMonoidHom.mem_ker.mp v.property,add_zero]
  let f (p : C × Q.ker) : A := ⟨_,(mem_filter.mp p.1.property).2 _ (eq p.1 p.2).symm⟩
  have hinj : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ he
    have h : r x + u.val = r y + v.val := congrArg Subtype.val he
    have hxy : x = y := Subtype.ext (by rw [← eq x u,h,eq])
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  refine ⟨C,fun h => h0 ((mem_filter.mp h).2 0 (map_zero Q).symm),?_,?_⟩
  · have h := Nat.card_le_card_of_injective f hinj
    rwa [Nat.card_prod,Nat.card_eq_fintype_card (α := C),Nat.card_eq_fintype_card (α := A),
      Fintype.card_coe,Fintype.card_coe] at h
  rintro _ ⟨b,rfl⟩ h
  exact mem_filter.mpr ⟨mem_image_of_mem Q (h b rfl),h⟩

namespace PlanarModel

variable {I P G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]
  {p k n q m L B D : ℕ} {a : P → G} {ι : ZMod q →+ G} {π : G →+ Cube n}
  {A : Finset (ZMod q)} {S : Finset P} {F : Cube n →+ ZMod n × ZMod n}
  (M : PlanarModel I L a ι π A S F)

noncomputable def mass (i : I) : ℝ := ((S.filter fun p => M.tag p = i).card:ℝ)/n

theorem mass_sum (f : I → Prop) [DecidablePred f] :
    ∑ i ∈ univ.filter f, M.mass i = ((S.filter fun p => f (M.tag p)).card:ℝ)/n := by
  rw [card_eq_sum_card_fiberwise (t := univ.filter f) (f := M.tag)
    (fun p h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩),Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i hi
  have h := (mem_filter.mp hi).2
  have he : ((S.filter fun p => f (M.tag p)).filter fun p => M.tag p = i) =
      S.filter fun p => M.tag p = i := by ext; simp only [mem_filter]; grind
  rw [he]; rfl

theorem vertical (hn : 0 < n) (e : Width.Chart) (T : Finset P) (ht : T ⊆ S)
    (hv : ∀ p ∈ T, (e (M.v (M.tag p))).1 = 0) (b : ZMod q) (hb : ∑ p ∈ T, a p = ι b) :
    QuotientAddGroup.mk' M.K (ι b) ∈ AddSubgroup.zmultiples (M.χ (e.symm (0,1))) := by
  obtain ⟨x,hx,hb'⟩ := M.incidence T ht b hb
  have he := congrArg e hx
  rw [map_sum,map_nsmul] at he
  have hz := congrArg Prod.fst he
  rw [Prod.fst_sum,Prod.smul_fst,sum_eq_zero hv,nsmul_eq_mul] at hz
  have h0 : (e x).1 = 0 := (mul_eq_zero.mp hz.symm).resolve_left (by exact_mod_cast hn.ne')
  have he' : e x = (e x).2 • ((0,1) : ℤ × ℤ) := by ext <;> simp [h0]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(e x).2,?_⟩
  rw [← map_zsmul,← map_zsmul,← he',e.symm_apply_apply,hb']

theorem vertical_mass [Finite G] (hp : p.Prime) (hn : n = p^k) {η : ℝ}
    (hη : 0 < η) (hD : (2 * 10^114 + 1 : ℝ) ≤ η * D) (hb : D^3 * B ≤ n)
    (he : π.ker = ι.range) (hf : Nat.card F.ker ≤ B*n)
    (hm : 1 ≤ m) (hq : 0 < q) (hA : A.card < m) (h0 : 0 ∉ A)
    (ha : ∀ T ⊆ S, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A)
    (e : Width.Chart) :
    let Q := (QuotientAddGroup.mk' M.K).comp ι
    let s := addOrderOf (M.χ (e.symm (0,1)))
    ∑ i ∈ univ.filter (fun i => (e (M.v i)).1 = 0), M.mass i ≤
      ↑(min m (Nat.card Q.ker*s)) + 1 + η := by
  let : NeZero q := ⟨hq.ne'⟩
  intro Q s
  have hn' : 0 < n := by rw [hn]; exact pow_pos hp.pos _
  let : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨H,hH,hl⟩ := M.line (e.symm (0,1))
  let T := S.filter fun p => (e (M.v (M.tag p))).1 = 0
  let U := AddSubgroup.zmultiples (M.χ (e.symm (0,1)))
  have hx : Nat.card (U.comap Q) ≤ Nat.card Q.ker*s := by
    simpa only [U,Nat.card_zmultiples] using map_bound Q (U.comap Q) U (fun _ h => h)
  have hs : ∀ p ∈ T, F (π (a p)) ∈ H := by
    intro p h
    obtain ⟨hp,hz⟩ := mem_filter.mp h
    apply hl _ hp
    let x := M.v (M.tag p)
    have eq : e x = (e x).2 • ((0,1) : ℤ × ℤ) := by change (e x).1 = 0 at hz; ext <;> simp [hz]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(e x).2,?_⟩
    rw [← map_zsmul,← eq,e.symm_apply_apply]
  have h := plane_line hp hn hη hD hb a π he F hf H hH T hs hm hq A hA h0 (U.comap Q) (by
    intro R hR hne b heq
    have hsub := hR.trans (filter_subset ..)
    exact ⟨ha R hsub hne b heq,M.vertical hn' e R hsub
      (fun p hp => (mem_filter.mp (hR hp)).2) b heq⟩)
  rw [M.mass_sum,div_le_iff₀ (Nat.cast_pos.mpr hn')]
  exact h.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (add_le_add_left (Nat.cast_le.mpr (min_le_min le_rfl hx)) _) _)
    (Nat.cast_nonneg _))

end PlanarModel
end UniformCount.Columns
