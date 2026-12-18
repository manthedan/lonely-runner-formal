module

public import UniformCount.ParitySlots
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Charge the additional members of each parity class to absent
nonzero parities. In a class of three, the three pair sums cannot
lie on one line, so even that class needs at least two free slots. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {g : (I → ℤ) → ParityVector 3}
  {z : I → I → ℤ}

namespace Slots
variable (H : Slots y g z)
include H

theorem three (S : Finset I) (eq : ∀ i ∈ S, ∀ j ∈ S, g (z i) = g (z j)) : S.card ≤ 3 := by
  classical
  by_contra! hl
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨k,hk,hd⟩ : ∃ k ∈ S, triple (y i) (y j) (y k) ≠ 0 := by
    by_contra! hf
    exact hl.not_ge (H.hv.plane_set H.apart H.hn hij S hf)
  have hlt : ({i,j,k} : Finset I).card < S.card := by
    have := card_insert_le i {j,k}
    have := card_insert_le j {k}
    rw [card_singleton] at this
    omega
  obtain ⟨d,hd',hne⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert,mem_singleton,not_or] at hne
  obtain ⟨p,hp,r,hr,hn',he⟩ := frame_pair S hi hj hk hd' hd
    (H.apart i d (Ne.symm hne.1)) (H.apart j d (Ne.symm hne.2.1)) (H.apart k d (Ne.symm hne.2.2))
  exact H.hv.no_pair H.apart H.hg.1 H.ray (fun e => hn' (congrArg y e)) (eq _ hp _ hr) he

def Free (y : I → XYZ) (g : (I → ℤ) → ParityVector 3) (z : I → I → ℤ) (p q : ParityVector 3) :=
  q ≠ 0 ∧ (∀ i, q ≠ g (z i)) ∧ ∃ i j, i ≠ j ∧ g (z i) = p ∧ g (z j) = p ∧
    ∃ b, Mixed y i j b ∧ g b = q

theorem unique {p r q} (hp : Free y g z p q) (hr : Free y g z r q) : p = r := by
  classical
  obtain ⟨_,_,i,j,hij,hi,hj,a,ha,ea⟩ := hp
  obtain ⟨_,_,k,l,hkl,hk,hl,b,hb,eb⟩ := hr
  obtain ⟨S,hs,hi',hj',_,_,hm⟩ := H.partners hij ha
  obtain ⟨hk',hl'⟩ := hm k l b hb (ea.trans eb.symm)
  have sub : ({i,j,k,l} : Finset I) ⊆ S := by simp [insert_subset_iff,hi',hj',hk',hl']
  by_contra hn
  have diff (u v) (hu : g (z u) = p) (hv : g (z v) = r) : u ≠ v := fun e =>
    hn (hu.symm.trans ((congrArg (g ∘ z) e).trans hv))
  have lt := (card_le_card sub).trans hs
  simp [hij,hkl,diff i k hi hk,diff i l hi hl,diff j k hj hk,diff j l hj hl] at lt

theorem charge (p : ParityVector 3) (R : Finset I) (hr : ∀ i ∈ R, g (z i) = p)
    (T : Finset (ParityVector 3)) (ht : ∀ q, Free y g z p q → q ∈ T) : R.card ≤ 1 + T.card := by
  classical
  by_contra! h
  have same (i) (hi : i ∈ R) (j) (hj : j ∈ R) := (hr i hi).trans (hr j hj).symm
  have cap := H.three R same
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < R.card)
  obtain ⟨a,ha,h0,hn⟩ := H.unused hij (same i hi j hj)
  have hta := ht (g a) ⟨h0,hn,i,j,hij,hr i hi,hr j hj,a,ha,rfl⟩
  have pos := card_pos.mpr (show T.Nonempty from ⟨_,hta⟩)
  have one := card_le_one.mp (by omega : T.card ≤ 1)
  have eq : R.card = 3 := by omega
  have plane (u) (hu : u ∈ R) (v) (hv : v ∈ R) (hne : u ≠ v) :
      ∀ k ∈ R, triple (y u) (y v) (y k) = 0 := by
    obtain ⟨b,hb,hb0,hb'⟩ := H.unused hne (same u hu v hv)
    have htb := ht (g b) ⟨hb0,hb',u,v,hne,hr u hu,hr v hv,b,hb,rfl⟩
    obtain ⟨S,_,hs,_,flat,_,has⟩ := H.partners hne hb
    intro k hk
    apply flat
    by_cases e : u = k
    · rwa [← e]
    obtain ⟨c,hc,hc0,hc'⟩ := H.unused e (same u hu k hk)
    have htc := ht (g c) ⟨hc0,hc',u,k,e,hr u hu,hr k hk,c,hc,rfl⟩
    exact (has u k c hc (one _ htb _ htc)).2
  have even : p = 0 := by
    by_contra hp
    have hh := H.hg.odd_plane H.hv H.apart H.hz hij (same i hi j hj) R hi hj
      (fun k hk => by rwa [hr k hk]) (plane i hi j hj hij)
    omega
  have nz : eval y a ≠ 0 := by
    intro he
    exact h0 ((H.hg.2 a 0 0 (by rw [he,map_zero])).trans H.hg.1.1)
  obtain ⟨t,ht',_⟩ := ha
  have par (u) (hu : u ∈ R) (v) (hv : v ∈ R) (hne : u ≠ v) :
      Parallel (eval y a) (y u + y v) := by
    obtain ⟨x,hx⟩ := H.mid (same u hu v hv)
    suffices hpar : Parallel (eval y a) (eval y x) by
      rw [← hx]; intro k l
      simp only [Pi.add_apply,mul_add,hpar k l]
    by_contra hnp
    obtain ⟨b,hb,hb0,hba⟩ := (mid_mixed hx).another H.hg ht' hnp
    apply hba
    refine one _ (ht _ ⟨hb0,?_,u,v,hne,hr u hu,hr v hv,b,hb,rfl⟩) _ hta
    intro k hk
    obtain ⟨S,_,_,_,hf,hs,_⟩ := H.partners hne hb
    have hk' : k ∉ R := fun e => hb0 (hk.trans ((hr k e).trans even))
    have small := H.hv.plane_set H.apart H.hn hne (insert k R) (by
      intro l hl
      rcases mem_insert.mp hl with rfl|hl
      · exact hf _ (hs _ hk)
      exact plane u hu v hv hne l hl)
    rw [card_insert_of_notMem hk'] at small
    omega
  obtain ⟨u,v,w,huv,huw,hvw,he⟩ := card_eq_three.mp eq
  have hu : u ∈ R := by simp [he]
  have hv : v ∈ R := by simp [he]
  have hw : w ∈ R := by simp [he]
  obtain ⟨l,hl⟩ := Function.ne_iff.mp nz
  apply H.apart u v huv
  intro r s
  have calc' (k) : eval y a l*y u k = eval y a k*y u l ∧ eval y a l*y v k = eval y a k*y v l := by
    have h1 := par u hu v hv huv l k
    have h2 := par u hu w hw huw l k
    have h3 := par v hv w hw hvw l k
    simp only [Pi.add_apply,mul_add] at h1 h2 h3
    constructor <;> linarith
  apply mul_left_cancel₀ (show eval y a l ≠ 0 from hl)
  apply mul_left_cancel₀ (show eval y a l ≠ 0 from hl)
  linear_combination eval y a l * y v s * (calc' r).1 - eval y a l * y v r * (calc' s).1 +
    eval y a r * y u l * (calc' s).2 - eval y a s * y u l * (calc' r).2

end Slots

theorem Vertex.count (h : Vertex y) (hi : Function.Injective y) (hn : ∀ i, y i ≠ 0) :
    Fintype.card I ≤ 8 ∧
    (Fintype.card I = 8 → ∃ i b, eval y b + eval y b = y i) := by
  classical
  obtain ⟨g,h0,hh,hg⟩ := colors y
  let z (i : I) : I → ℤ := Pi.single i 1
  have H : Slots y g z := ⟨h,hn,hi,⟨⟨h0,hh⟩,hg⟩,by intro i; simp [z,eval,Pi.single_apply]⟩
  let C := univ.image (g ∘ z)
  let R p := univ.filter fun i => g (z i) = p
  let T p := univ.filter (Slots.Free y g z p)
  have sum := sum_le_sum (s := C) fun p _ => H.charge p (R p)
    (fun _ hi => (mem_filter.mp hi).2) (T p) (fun _ he => mem_filter.mpr ⟨mem_univ _,he⟩)
  have eq : ∑ p ∈ C, (R p).card = Fintype.card I := by
    simp only [R,card_eq_sum_ones]
    rw [sum_fiberwise_of_maps_to (t := C) (g := fun i => g (z i)) (fun i hi =>
      mem_image_of_mem (g ∘ z) hi : ∀ i ∈ univ, g (z i) ∈ C)]
    simp
  have ht : (C.biUnion T).card = ∑ p ∈ C, (T p).card := card_biUnion (by
    intro p _ q _ hn
    exact disjoint_left.mpr fun _ hp hq => hn (H.unique (mem_filter.mp hp).2 (mem_filter.mp hq).2))
  have hd : Disjoint C (C.biUnion T) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hx'
    obtain ⟨_,hn,_⟩ := (mem_filter.mp hp).2
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hn i rfl
  rw [eq,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,← ht,← card_union_of_disjoint hd] at sum
  have card : Fintype.card (ParityVector 3) = 8 := by simp [ParityVector,ZMod.card]
  refine ⟨sum.trans ((C ∪ C.biUnion T).card_le_univ.trans_eq card),fun he => ?_⟩
  have full := eq_univ_of_card _ (show (C ∪ C.biUnion T).card = Fintype.card (ParityVector 3) from
    le_antisymm (card_le_univ _) (card.le.trans (he.ge.trans sum)))
  have mem : 0 ∈ C ∪ C.biUnion T := by simp [full]
  rcases mem_union.mp mem with hc|ht
  · obtain ⟨i,_,hi⟩ := mem_image.mp hc
    obtain ⟨b,hb⟩ := H.hg.even (z i) hi
    exact ⟨i,b,hb.trans (H.hz i)⟩
  obtain ⟨p,_,hp⟩ := mem_biUnion.mp ht
  exact ((mem_filter.mp hp).2.1 rfl).elim

theorem Vertex.eight (h : Vertex y) (hi : Function.Injective y) (hn : ∀ i, y i ≠ 0) :
    Fintype.card I ≤ 8 := (h.count hi hn).1

end UniformCount.Columns
