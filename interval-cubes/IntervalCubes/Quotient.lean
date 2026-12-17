module

public import IntervalCubes.Step
public import IntervalCubes.OrdRows
public import IntervalCubes.Progression

/-! Reduce modulo the index of the sumset stabilizer. The quotient
sumset has trivial period, and Kneser's inequality forces the exact
cardinalities. The two-atom argument and the single-run lemma then give
a unit coordinate covering the original set by the open middle third. -/

@[expose] public section

open Finset
open scoped Pointwise

namespace IntervalCubes.Kneser

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {S X Y H : Finset G} {a b t : G}

/-- The sumset stabilizer, now viewed as a subgroup. -/
def stabilizer (S : Finset G) : AddSubgroup G where
  carrier := ↑(period (S+S))
  zero_mem' := zero_period _
  add_mem' := fun hx hy => period_add hx hy
  neg_mem' := fun hx => period_neg hx

variable {m d : ℕ} [NeZero m] [NeZero d]

lemma reduction_kernel (H : AddSubgroup (ZMod m)) (hd : H.index = d) (hdm : d ∣ m) :
    (ZMod.castHom hdm (ZMod d)).toAddMonoidHom.ker = H := by
  let f := (ZMod.castHom hdm (ZMod d)).toAddMonoidHom
  have hi : f.ker.index = d := by
    rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (show Function.Surjective f from
      ZMod.castHom_surjective hdm),AddSubgroup.card_top,Nat.card_eq_fintype_card,ZMod.card]
  apply AddSubgroup.eq_of_le_of_card_ge
  · intro x hx
    change ZMod.castHom hdm (ZMod d) x = 0 at hx
    rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff] at hx
    obtain ⟨k,hk⟩ := hx
    have h := H.nsmul_index_mem (k : ZMod m)
    rw [hd,nsmul_eq_mul,← Nat.cast_mul,← hk,ZMod.natCast_zmod_val] at h
    exact h
  · have hh := H.index_mul_card
    have hf := f.ker.index_mul_card
    rw [hd] at hh
    rw [hi] at hf
    exact (Nat.eq_of_mul_eq_mul_left (NeZero.pos d) (hh.trans hf.symm)).le

lemma image_dense (A : Finset (ZMod m)) (h : m < 3 * #A) (hdm : d ∣ m) :
    d < 3 * #(A.image (ZMod.castHom hdm (ZMod d))) := by
  let f := ZMod.castHom hdm (ZMod d)
  let R := (A.image f).image ZMod.val
  have sub : R ⊆ range d := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (ZMod.val_lt _)
  have count := residue_count (NeZero.pos d) (Nat.coprime_one_left _) 0 (m/d) R sub
  rw [Nat.div_mul_cancel hdm,zero_add] at count
  have incl : A.image ZMod.val ⊆ (Ico 0 m).filter fun x => 1*x % d ∈ R := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,ZMod.val_lt _⟩,
      mem_image.mpr ⟨f a,mem_image_of_mem f ha,?_⟩⟩
    rw [one_mul,show f a = (a.val : ZMod d) by rw [ZMod.castHom_apply,ZMod.cast_eq_val],
      ZMod.val_natCast]
  have hh := card_le_card incl
  rw [count,card_image_of_injective A (ZMod.val_injective m)] at hh
  unfold R at hh
  rw [card_image_of_injective _ (ZMod.val_injective d)] at hh
  apply Nat.lt_of_mul_lt_mul_left (a := m/d)
  rw [Nat.div_mul_cancel hdm,mul_left_comm]
  change m < 3 * (m / d * #(A.image f))
  omega

lemma image_critical {A : Finset (ZMod m)} (h : m < 3 * #A) (hf : Disjoint A (A+A))
    (hi : (stabilizer A).index = d) (hdm : d ∣ m) :
    Critical (A.image (ZMod.castHom hdm (ZMod d))) := by
  let f := ZMod.castHom hdm (ZMod d)
  let S := A.image f
  have lift : ∀ x, f x ∈ S+S ↔ x ∈ A+A := by
    intro x
    unfold S
    rw [← image_add]
    refine ⟨fun he => ?_,mem_image_of_mem _⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp he
    have ht : x-y ∈ (stabilizer A) := by
      rw [← reduction_kernel _ hi hdm]
      change f (x-y) = 0
      rw [map_sub,he,sub_self]
    simpa using mem_period.mp (show x-y ∈ period (A+A) from ht) y hy
  have dis : S+S ⊆ Sᶜ := by
    intro x hx
    refine mem_compl.mpr fun he => ?_
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact disjoint_left.mp hf hy ((lift y).mp hx)
  have rigid : ∀ t ∈ period (S+S), t = 0 := by
    intro t ht
    obtain ⟨x,rfl⟩ := ZMod.castHom_surjective hdm t
    have hx : x ∈ stabilizer A := by
      change x ∈ period (A+A)
      apply mem_period.mpr
      intro a ha
      apply (lift _).mp
      rw [map_add]
      exact mem_period.mp ht _ ((lift _).mpr ha)
    rw [← reduction_kernel _ hi hdm] at hx
    exact hx
  have hd : d < 3 * #S := image_dense A h hdm
  have hn := card_pos.mp (show 0 < #S by omega)
  have hk := kneser hn hn
  have := card_le_card (extend S (zero_period (S+S)))
  have := card_le_card dis
  have := card_add_card_compl S
  have := ZMod.card d
  have hc : #(period (S+S)) ≤ 1 :=
    card_le_one.mpr fun a ha b hb => (rigid a ha).trans (rigid b hb).symm
  have eq : S+S = Sᶜ := eq_of_subset_of_card_le dis (by omega)
  refine ⟨by change 3 * #S = _; omega,eq,?_⟩
  intro t ht
  apply rigid
  apply mem_period.mpr
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
  exact mem_add.mpr ⟨a,ha,b+t,mem_period.mp ht b hb,(add_assoc ..).symm⟩

end IntervalCubes.Kneser

namespace IntervalCubes

open Kneser

/-- Covering interval lemma for a cyclic ambient group. -/
theorem cover {m : ℕ} [NeZero m] {S : Finset (ZMod m)} (hf : Disjoint S (S + S))
    (h : m < 3 * S.card) :
    ∃ d u : ℕ, d % 3 = 2 ∧ d ∣ m ∧ Nat.Coprime u d ∧ u < d ∧ ∀ v ∈ S, arc d u v.val := by
  let d := (stabilizer S).index
  have hd : 0 < d := AddSubgroup.index_pos
  have : NeZero d := ⟨hd.ne'⟩
  have hdm : d ∣ m := by simpa [Nat.card_eq_fintype_card,ZMod.card] using
    (stabilizer S).index_dvd_card
  have hc := image_critical h hf (show (stabilizer S).index = d from rfl) hdm
  have he := hc.size
  rw [ZMod.card] at he
  obtain ⟨u,hu,hl,hb⟩ := progression _ hc hc.step
  refine ⟨d,u,by omega,hdm,hu,hl,?_⟩
  intro v hv
  have hh := hb _ (mem_image_of_mem _ hv)
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast] at hh
  simpa only [arc,Nat.mul_mod_mod] using hh

end IntervalCubes
