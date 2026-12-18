module

public import UniformCount.RowExchange
public import UniformCount.PoolSection
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

/-! Size bounds for the exchange group and for the corrected second row. -/

@[expose] public section
namespace UniformCount.Row
open Finset

abbrev Cube (n : ℕ) := ZMod n × ZMod n × ZMod n

variable {n w B D : ℕ} [NeZero n] {I : Type}

omit [NeZero n] in
theorem kills (v : Cube n) : n • v = 0 := by
  rcases v with ⟨x,y,z⟩
  exact Prod.ext (show n • x = 0 by simp [nsmul_eq_mul]) (Prod.ext
    (show n • y = 0 by simp [nsmul_eq_mul]) (show n • z = 0 by simp [nsmul_eq_mul]))

theorem cube_size (n : ℕ) : Nat.card (Cube n) = n^3 := by
  simp only [Cube,Nat.card_prod,Nat.card_zmod]; ring

private theorem cyclic_size (hw : 0 < w) :
    Nat.card (w • AddMonoidHom.id (ZMod n)).ker ≤ w := by
  let K := (w • AddMonoidHom.id (ZMod n)).ker
  have h := cyclic_kernel_bound (0 : ZMod n →+ ZMod n) (ι := AddMonoidHom.id _)
    (by ext x; exact ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩) K hw (fun x hx _ => hx)
  change Nat.card K ≤ w
  simpa using h

private theorem cube_torsion (hw : 0 < w) (U : AddSubgroup (Cube n)) :
    Nat.card (w • U.subtype).ker ≤ w^3 := by
  let K := (w • AddMonoidHom.id (ZMod n)).ker
  let T := (w • U.subtype).ker
  have hz (x : T) : w • (x.val.val : Cube n) = 0 := x.property
  let j (x : T) : K × K × K :=
    (⟨_,congrArg Prod.fst (hz x)⟩, ⟨_,congrArg (fun v => v.2.1) (hz x)⟩,
      ⟨_,congrArg (fun v => v.2.2) (hz x)⟩)
  have hj : Function.Injective j := by
    intro x y he
    exact Subtype.ext (Subtype.ext (Prod.ext
      (congrArg (fun u => u.1.val) he) (Prod.ext (congrArg (fun u => u.2.1.val) he)
        (congrArg (fun u => u.2.2.val) he))))
  apply (Nat.card_le_card_of_injective j hj).trans
  rw [Nat.card_prod,Nat.card_prod,show Nat.card K*(Nat.card K*Nat.card K) = Nat.card K^3 by ring]
  exact Nat.pow_le_pow_left (cyclic_size hw) _

theorem map_bound {G H : Type} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]
    (f : G →+ H) (U : AddSubgroup G) (K : AddSubgroup H) (h : ∀ x ∈ U, f x ∈ K) :
    Nat.card U ≤ Nat.card f.ker * Nat.card K := by
  let g := f.comp U.subtype
  have hk : Nat.card g.ker ≤ Nat.card f.ker :=
    Nat.card_le_card_of_injective (fun x : g.ker => (⟨x.val.val,x.property⟩ : f.ker))
      (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => z.val) he)))
  rw [← AddSubgroup.card_ker_mul_card_range g]
  apply Nat.mul_le_mul hk
  exact AddSubgroup.card_le_of_le (by rintro _ ⟨x,rfl⟩; exact h _ x.property)

/-- Modulo the exchange subgroup, w times the retained group is cyclic.
The torsion overhead is at most w cubed. -/
theorem volume {y : I → ℤ} {v : I → Cube n} {S : Finset I}
    (hw : 0 < w) (hw' : w ≤ B) (K : AddSubgroup (Cube n))
    (b : Cube n ⧸ K) (hc : Coherent y w ((QuotientAddGroup.mk' K) ∘ v) S b)
    (hd : n^3 < D * Nat.card (AddSubgroup.closure (↑(S.image v) : Set (Cube n)))) :
    n^2 < D * B^3 * Nat.card K := by
  let U := AddSubgroup.closure (↑(S.image v) : Set (Cube n))
  let q := QuotientAddGroup.mk' K
  let H := AddSubgroup.zmultiples b
  have hs : U ≤ H.comap (q.comp (w • AddMonoidHom.id _)) := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    change q (w • v i) ∈ H
    rw [map_nsmul]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨_,(hc.2.2 i hi).symm⟩
  have hcap := map_bound q (w • U.subtype).range H (by
    rintro _ ⟨x,rfl⟩; exact hs x.property)
  have hk : q.ker = K := QuotientAddGroup.ker_mk' _
  have hh : Nat.card H ≤ n := by
    rw [Nat.card_zmultiples]
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n))
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective K b
    rw [← map_nsmul,kills,map_zero]
  rw [hk] at hcap
  have hu : Nat.card U ≤ B^3 * (Nat.card K*n) := by
    rw [← AddSubgroup.card_ker_mul_card_range (w • U.subtype)]
    exact Nat.mul_le_mul ((cube_torsion hw U).trans (Nat.pow_le_pow_left hw' _))
      (hcap.trans (Nat.mul_le_mul_left _ hh))
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le n)
  rw [← pow_succ]
  exact hd.trans_le ((Nat.mul_le_mul_left D hu).trans (by ring_nf; exact le_rfl))

theorem first_size (f : Cube n →+ ZMod n) (hf : n ≤ B * Nat.card f.range) :
    Nat.card f.ker ≤ B*n^2 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero (NeZero.ne n))
  apply (Nat.mul_le_mul_left _ hf).trans
  rw [mul_left_comm,AddSubgroup.card_ker_mul_card_range,cube_size]
  exact le_of_eq (by ring)

/-- On the old kernel the correction term vanishes. -/
theorem correct {y : I → ℤ} {v : I → Cube n} {S : Finset I}
    (hw : 0 < w) (hw' : w ≤ B) (f : Cube n →+ ZMod n)
    (hf : n ≤ B * Nat.card f.range) (hy : ∀ i ∈ S, f (v i) = y i)
    (H : AddSubgroup (Cube n)) (hH : H ≤ f.ker)
    (g : Cube n →+ ZMod n) (hg : n ≤ D * Nat.card (g.comp H.subtype).range)
    (z : ZMod n) (R : ℕ)
    (he : ∀ i ∈ S, Near (Int.castAddHom (ZMod n)) R (w • g (v i) - y i • z)) :
    ∃ l : Cube n →+ ZMod n, Nat.card (f.prod l).ker ≤ B*D*B*n ∧
      ∀ i ∈ S, ∃ t : ℤ, l (v i) = t ∧ t.natAbs ≤ R := by
  let l := w • g - (AddMonoidHom.mulRight z).comp f
  have hl (x) : l x = w • g x - f x * z := rfl
  refine ⟨l,?_,fun i hi => ?_⟩
  · let u := l.comp f.ker.subtype
    let a := w • AddMonoidHom.id (ZMod n)
    have bound := map_bound a (g.comp H.subtype).range u.range (by
      rintro _ ⟨x,rfl⟩
      refine ⟨⟨x.val,hH x.property⟩,?_⟩
      change l x.val = w • g x.val
      rw [hl,AddMonoidHom.mem_ker.mp (hH x.property),zero_mul,sub_zero])
    have hsize : n ≤ D*(B*Nat.card u.range) := hg.trans (Nat.mul_le_mul_left _
      (bound.trans (Nat.mul_le_mul_right _ ((cyclic_size hw).trans hw'))))
    have hinj : Nat.card (f.prod l).ker ≤ Nat.card u.ker := by
      let j (x : (f.prod l).ker) : u.ker := ⟨⟨x.val,congrArg Prod.fst
        (AddMonoidHom.mem_ker.mp x.property)⟩,congrArg Prod.snd (AddMonoidHom.mem_ker.mp x.property)⟩
      exact Nat.card_le_card_of_injective j (fun _ _ h => Subtype.ext
        (congrArg (fun t => t.val.val) h))
    apply hinj.trans
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero (NeZero.ne n))
    apply (Nat.mul_le_mul_left _ hsize).trans
    calc
      _ = D*B*(Nat.card u.ker * Nat.card u.range) := by ring
      _ ≤ D*B*(B*n^2) := by rw [AddSubgroup.card_ker_mul_card_range]; exact
          Nat.mul_le_mul_left _ (first_size f hf)
      _ = _ := by ring
  · rw [hl,hy i hi,← zsmul_eq_mul]
    exact he i hi

end UniformCount.Row
