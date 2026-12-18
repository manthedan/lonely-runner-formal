module

public import UniformCount.PlaneFixed
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Choose

/-! The possible sets of retained classes are finite at fixed height.
Choose the pruning scale before their exchange and rounding constants. -/

public section
namespace UniformCount.Columns
open Finset Row

theorem prune_tags {P I : Type} [DecidableEq P] [Fintype I] [DecidableEq I]
    (a : P → I) (S : Finset P) (h : ℕ) (hs : Fintype.card I * h < S.card) :
    ∃ (Y : Finset I) (_ : Nonempty Y) (tag : P → Y) (U : Finset P),
      U ⊆ S ∧ S.card ≤ U.card + Fintype.card I * h ∧
      (∀ p ∈ U, (tag p).val = a p) ∧ (∀ i, h ≤ (U.filter fun p => tag p = i).card) := by
  let Y := univ.filter fun i => h ≤ (S.filter fun p => a p = i).card
  let U := S.filter fun p => a p ∈ Y
  have sub : U ⊆ S := filter_subset ..
  have loss : (S \ U).card ≤ Fintype.card I * h := by
    rw [card_eq_sum_card_fiberwise (s := S \ U) (t := univ) (f := a) (fun _ _ => mem_univ _),
      ← card_univ,← smul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    by_cases hi : i ∈ Y
    · have he : ((S \ U).filter fun p => a p = i) = ∅ := by unfold U; grind
      simp [he]
    exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans
      (le_of_not_ge fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  rw [card_sdiff_of_subset sub] at loss
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < U.card)
  let j : Y := ⟨_,(mem_filter.mp hp).2⟩
  let tag (p : P) : Y := if hx : a p ∈ Y then ⟨_,hx⟩ else j
  have ht (p) (hp : p ∈ U) : (tag p).val = a p := by simp [tag,(mem_filter.mp hp).2]
  refine ⟨Y,⟨j⟩,tag,U,sub,by omega,ht,fun i => (mem_filter.mp i.property).2.trans (card_le_card ?_)⟩
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have hu : x ∈ U := mem_filter.mpr ⟨hx,he.symm ▸ i.property⟩
  exact mem_filter.mpr ⟨hu,Subtype.ext ((ht x hu).trans he)⟩

theorem uniform_split (m L B J X : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (hJ : 1 ≤ J) :
    ∃ M N : ℕ, ∀ n ≥ N, ∀ [NeZero n] (P G : Type) [DecidableEq P] [AddCommGroup G] [Finite G]
      (q : ℕ) (a : P → G) (ι : ZMod q →+ G) (π : G →+ Cube n), π.ker = ι.range →
      ∀ A : Finset (ZMod q), A.card < m →
      (∀ T : Finset P, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A) →
      ∀ (F : Cube n →+ ZMod n × ZMod n), Nat.card F.ker ≤ B*n →
      ∀ S : Finset P, n < S.card → S.card ≤ X*n →
      (∀ p ∈ S, ∃ y : XY, F (π (a p)) = reduceXY n y ∧ ∀ j, (y j).natAbs ≤ B) →
      (∀ U ⊆ S, L*(S.card-U.card) ≤ n →
        n^3 < J * Nat.card (AddSubgroup.closure (↑(U.image (π ∘ a)) : Set (Cube n)))) →
      ∃ U ⊆ S, L*(S.card-U.card) ≤ n ∧
        (Third F (π ∘ a) U M ∨ PlanarData L B a ι π A U F) := by
  classical
  let T := Fintype.piFinset fun _ : Fin 2 => Icc (-(B:ℤ)) B
  let H := L*(Fintype.card T+1)
  have hH : 1 ≤ H := Nat.mul_pos hL (Nat.succ_pos _)
  have hy (Y : Finset T) : Function.Injective (fun i : Y => i.val.val) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  have hB (Y : Finset T) (i : Y) (j) : (i.val.val j).natAbs ≤ B := by
    have := mem_Icc.mp (Fintype.mem_piFinset.mp i.val.property j); omega
  choose! M N h using fun (Y : Finset T) (_ : Nonempty Y) =>
    fixed_split (fun i : Y => i.val.val) (hy Y) (hB Y) m L H J X hm hL hH hJ
  refine ⟨univ.sup M,univ.sup N,?_⟩
  intro n hn _ P G _ _ _ q a ι π he A hA ha F hf S hs hx hv hd
  have pick (p) : ∃ i : T, p ∈ S → F (π (a p)) = reduceXY n i.val := by
    by_cases hp : p ∈ S
    · obtain ⟨y,hp',hb⟩ := hv p hp
      exact ⟨⟨y,Fintype.mem_piFinset.mpr fun j => mem_Icc.mpr (by have := hb j; omega)⟩,fun _ => hp'⟩
    exact ⟨⟨0,Fintype.mem_piFinset.mpr fun _ => by simp⟩,fun h => (hp h).elim⟩
  choose v hv' using pick
  have hh : Fintype.card T * (n/H) ≤ n :=
    (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_left _ hL : Fintype.card T+1 ≤ H))).trans (Nat.mul_div_le ..)
  obtain ⟨Y,hY,tag,U,hu,hl,ht,hsize⟩ := prune_tags v S (n/H) (hh.trans_lt hs)
  have loss (W : Finset P) (hw : U.card ≤ W.card+n/H) : L*(S.card-W.card) ≤ n := by
    apply le_trans _ (Nat.mul_div_le n H)
    unfold H at hw hl ⊢
    rw [mul_assoc,Nat.succ_mul]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr (by omega))
  obtain ⟨W,hw,hw',hout⟩ := h Y hY n ((le_sup (f := N) (mem_univ Y)).trans hn)
    P G q a ι π he A hA ha F hf U ((card_le_card hu).trans hx) tag
    (fun p hp => by rw [ht p hp]; exact hv' _ (hu hp)) hsize
    (fun W hw hl => hd W (hw.trans hu) (loss W hl))
  refine ⟨W,hw.trans hu,loss W hw',hout.imp_left ?_⟩
  rintro ⟨g,hg,hg'⟩
  have hb := le_sup (f := M) (mem_univ Y)
  exact ⟨g,hg.trans hb,fun p h => (hg' p h).mono hb⟩

end UniformCount.Columns
