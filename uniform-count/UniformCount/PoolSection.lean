module

public import UniformCount.Configurations
public import UniformCount.Sections
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The extra kernel in Projection §3. Work on the projected subgroup
itself, without assuming it is a direct summand of the vector group. -/

public section
namespace UniformCount
open Finset
variable {I J G V : Type} [DecidableEq I] [DecidableEq J]
  [AddCommGroup G] [AddCommGroup V] {b n q R : ℕ}

theorem cyclic_kernel_bound [Finite G] (π : G →+ V) {ι : ZMod q →+ G}
    (he : π.ker = ι.range) (K : AddSubgroup G) (hb : 0 < b)
    (h : ∀ x ∈ K, π x = 0 → b • x = 0) :
    Nat.card K ≤ b * Nat.card (K.map π) := by
  let f := π.comp K.subtype
  let : IsAddCyclic π.ker := he.symm ▸ isAddCyclic_of_surjective ι.rangeRestrict
    ι.rangeRestrict_surjective
  let j : f.ker →+ π.ker :=
    (K.subtype.comp f.ker.subtype).codRestrict π.ker (fun x => x.property)
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : π.ker => z.val) h))
  let e := zmodAddCyclicAddEquiv (isAddCyclic_of_injective j hj)
  have hd : Nat.card f.ker ∣ b := by
    rw [← ZMod.natCast_eq_zero_iff]
    apply e.injective
    rw [← mul_one (b : ZMod (Nat.card f.ker)), ← nsmul_eq_mul, map_nsmul, map_zero]
    exact Subtype.ext (Subtype.ext (h _ (e 1).val.property (e 1).property))
  have hr : f.range = K.map π := by rw [AddMonoidHom.range_comp, K.range_subtype]
  rw [← AddSubgroup.card_ker_mul_card_range f, hr]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hb hd)

namespace Switch

/-- Each available component costs at most R labels. An intact pool
realizes arbitrary projected differences on its own label. -/
theorem pool_section (a : I → G) (π : G →+ V) (H : AddSubgroup V)
    (tag : I → J) (P : Switch I → Prop) (D : Finset I)
    (hc : ∀ e, P e → (e.used.image tag).card ≤ R)
    (hv : ∀ e, P e → π (delta a e) ∈ H)
    (clean : ∀ e, Config P e → Disjoint D e.used → π (delta a e) = 0 → b • delta a e = 0)
    (T : Finset J) (ht : R + 3 ≤ T.card) (hd : Disjoint T (D.image tag))
    (cover : ∀ j ∈ T, ∀ v : H, ∃ e, P e ∧ (∀ i ∈ e.used, tag i = j) ∧ π (delta a e) = v) :
    ∃ F : H →+ G, ∀ x ∈ AddSubgroup.closure
      {x | ∃ e, P e ∧ Disjoint D e.used ∧ delta a e = x},
      ∃ v : H, π x = v ∧ b • x = F v := by
  choose E hP htag hπ using fun j : T => cover j j.property
  have fresh (j : T) (v : H) : Disjoint D (E j v).used := by
    refine disjoint_left.mpr fun i hi he => disjoint_left.mp hd j.property ?_
    exact mem_image.mpr ⟨i, hi, htag j v i he⟩
  have sep {j k : T} (hne : j ≠ k) (v w : H) : Disjoint (E j v).used (E k w).used :=
    disjoint_left.mpr fun i hi hi' =>
      hne (Subtype.ext ((htag j v i hi).symm.trans (htag k w i hi')))
  let f (j : T) (v : H) := b • delta a (E j v)
  have pair {j k : T} (hne : j ≠ k) (v : H) : f j v + f k (-v) = 0 := by
    have hdis := sep hne v (-v)
    have h := clean _ (.pair (hP _ _) (hP _ _) hdis)
      (by rw [used_join, disjoint_union_right]; exact ⟨fresh .., fresh ..⟩)
      (by rw [delta_join _ hdis, map_add, hπ, hπ]; simp)
    rwa [delta_join _ hdis, smul_add] at h
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := two_lt_card.mp (show 2 < T.card by omega)
  let u : T := ⟨i,hi⟩
  let v : T := ⟨j,hj⟩
  let w : T := ⟨k,hk⟩
  have huv : u ≠ v := fun h => hij (congrArg Subtype.val h)
  have huw : u ≠ w := fun h => hik (congrArg Subtype.val h)
  have hvw : v ≠ w := fun h => hjk (congrArg Subtype.val h)
  have triple (x y : H) : f u x + f v y + f w (-(x+y)) = 0 := by
    let z := -(x+y)
    have h₁ := sep huv x y
    have h₂ := sep huw x z
    have h₃ := sep hvw y z
    have h₄ : Disjoint ((E u x).join (E v y)).used (E w z).used := by
      rw [used_join, disjoint_union_left]; exact ⟨h₂, h₃⟩
    have h := clean _ (.triple (hP _ _) (hP _ _) (hP _ _) h₁ h₂ h₃)
      (by simp only [used_join, disjoint_union_right]; exact ⟨⟨fresh .., fresh ..⟩, fresh ..⟩)
      (by rw [delta_join _ h₄, delta_join _ h₁, map_add, map_add, hπ, hπ, hπ]; simp [z])
    rwa [delta_join _ h₄, delta_join _ h₁, smul_add, smul_add] at h
  obtain ⟨F, hu, hv', _⟩ := common_section (f u) (f v) (f w)
    (fun x => ⟨pair huv x, pair huw x, pair hvw x⟩) triple
  have agree (j : T) (x : H) : f j x = F x := by
    by_cases hj : j = v
    · rw [hj, hv']
    have ht := pair hj x
    rw [hv', map_neg, ← sub_eq_add_neg, sub_eq_zero] at ht
    exact ht
  refine ⟨F, ?_⟩
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨e, he, hD, rfl⟩ := hx
    let y : H := ⟨π (delta a e), hv _ he⟩
    obtain ⟨l,hl,hout⟩ := exists_mem_notMem_of_card_lt_card
      ((hc _ he).trans_lt (show R < T.card by omega))
    let j : T := ⟨l,hl⟩
    have hdis : Disjoint e.used (E j (-y)).used :=
      disjoint_left.mpr fun i hi hi' => hout (mem_image.mpr ⟨i,hi,htag j _ _ hi'⟩)
    have h := clean _ (.pair he (hP _ _) hdis)
      (by rw [used_join, disjoint_union_right]; exact ⟨hD,fresh ..⟩)
      (by rw [delta_join _ hdis, map_add, hπ]; exact add_neg_cancel _)
    rw [delta_join _ hdis, smul_add] at h
    change b • delta a e + f j (-y) = 0 at h
    rw [agree, map_neg, ← sub_eq_add_neg, sub_eq_zero] at h
    exact ⟨y,rfl,h⟩
  | zero => exact ⟨0, map_zero _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x',hx,he⟩ := hx
    obtain ⟨y',hy,hf⟩ := hy
    exact ⟨x'+y', by rw [map_add, hx, hy]; rfl, by rw [smul_add, he, hf, map_add]⟩
  | neg x _ hx =>
    obtain ⟨x',hx,he⟩ := hx
    exact ⟨-x', by rw [map_neg, hx]; rfl, by rw [smul_neg, he, map_neg]⟩

end Switch
end UniformCount
