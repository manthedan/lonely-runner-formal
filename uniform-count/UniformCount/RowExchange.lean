module

public import UniformCount.Switching
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! The one-row test. A pivot has the least nonzero absolute height w,
oriented positively. Only pivot positions are needed on the left of an
exchange. For each other height z compare w copies with z pivot copies,
moving negative terms to the right. -/

@[expose] public section
namespace UniformCount.Row
open Finset Switch

variable {I V : Type} [DecidableEq I] [AddCommGroup V] {B w D : ℕ}
  {y : I → ℤ} {S : Finset I}

def fibre (y : I → ℤ) (S : Finset I) (z : ℤ) := S.filter fun i => y i = z

def Thick (y : I → ℤ) (S : Finset I) (B : ℕ) :=
  ∀ i ∈ S, B ≤ (fibre y S (y i)).card

def Coherent (y : I → ℤ) (w : ℕ) (v : I → V) (S : Finset I) (b : V) :=
  (∀ i ∈ S, y i = w → v i = b) ∧
  (∀ i ∈ S, ∀ j ∈ S, y i = y j → v i = v j) ∧
  (∀ i ∈ S, w • v i = y i • b)

def Move (y : I → ℤ) (w : ℕ) (e : Switch I) :=
  (∃ i j, y i = w ∧ y j = w ∧ e = ⟨{i},{j}⟩) ∨
  ∃ (z : ℤ) (T P : Finset I), z ≠ w ∧ T.card = w ∧ P.card = z.natAbs ∧
    (∀ i ∈ T, y i = z) ∧ (∀ i ∈ P, y i = w) ∧
    e = if z < 0 then ⟨∅, T ∪ P⟩ else ⟨P,T⟩

theorem Move.left_pivot {e : Switch I} (h : Move y w e) : ∀ i ∈ e.left, y i = w := by
  rcases h with ⟨i,j,hi,_,rfl⟩ | ⟨z,T,P,_,_,_,_,hp,rfl⟩
  · simpa
  split <;> simp_all

theorem Move.vanish {v : I → V} {b : V} (hc : Coherent y w v S b)
    (hw : 0 < w) {e : Switch I} (he : Move y w e) (hs : e.used ⊆ S) :
    delta v e = 0 := by
  rcases he with ⟨i,j,hi,hj,rfl⟩ | ⟨z,T,P,hz,ht,hp,hT,hP,rfl⟩
  · simp [used] at hs
    simp [delta,hc.1 i (hs (by simp)) hi,hc.1 j (hs (by simp)) hj]
  have hsub : T ∪ P ⊆ S := by split at hs <;> simpa [used,union_comm] using hs
  have hd : Disjoint T P := disjoint_left.mpr fun i hi hj => hz ((hT i hi).symm.trans (hP i hj))
  obtain ⟨i,hi⟩ := card_pos.mp (ht.symm ▸ hw : 0 < T.card)
  have hti := hsub (mem_union_left _ hi)
  have h₁ : ∑ j ∈ T, v j = z • b := by
    rw [sum_congr rfl (fun j hj => hc.2.1 j (hsub (mem_union_left _ hj)) i hti
      ((hT j hj).trans (hT i hi).symm)), sum_const, ht,hc.2.2 i hti,hT i hi]
  have h₂ : ∑ j ∈ P, v j = z.natAbs • b := by
    rw [sum_congr rfl (fun j hj => hc.1 j (hsub (mem_union_right _ hj)) (hP j hj)),sum_const,hp]
  split
  next h => simp [delta,sum_union hd,h₁,h₂,← natCast_zsmul,abs_of_neg h]
  next h => simp [delta,h₁,h₂,← natCast_zsmul,abs_of_nonneg (le_of_not_gt h)]

/-- Signed error bounds also work in an arbitrary quotient by taking the
zero map for α and radius zero. -/
def Near (α : ℤ →+ V) (D : ℕ) (v : V) := ∃ t : ℤ, v = α t ∧ t.natAbs ≤ D

variable {α : ℤ →+ V} {x z : V} {E : ℕ}

theorem Near.add (hx : Near α D x) (hz : Near α E z) : Near α (D+E) (x+z) := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hz
  exact ⟨_,(map_add α a b).symm,(Int.natAbs_add_le ..).trans (Nat.add_le_add ha hb)⟩

theorem Near.sub (hx : Near α D x) (hz : Near α E z) : Near α (D+E) (x-z) := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hz
  exact ⟨_,(map_sub α a b).symm,(Int.natAbs_sub_le ..).trans (Nat.add_le_add ha hb)⟩

theorem Near.mono (hx : Near α D x) (h : D ≤ E) : Near α E x := by
  obtain ⟨a,rfl,ha⟩ := hx
  exact ⟨a,rfl,ha.trans h⟩

theorem Near.sum (T : Finset I) (v : I → V) (h : ∀ i ∈ T, Near α D (v i)) :
    Near α (T.card * D) (∑ i ∈ T, v i) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i T hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm (T.card*D)]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem near_bot (h : Near (0 : ℤ →+ V) D x) : x = 0 := by
  obtain ⟨t,ht,_⟩ := h
  exact ht

/-- A common pivot sample and a common center in each class suffice.
Each position gets a small local set of endpoints. -/
structure Samples (y : I → ℤ) (w B : ℕ) (S : Finset I) where
  pivot : I
  hp : pivot ∈ S
  yp : y pivot = w
  P : Finset I
  hP : P ⊆ fibre y S w
  size : P.card = B
  c : ℤ → I
  W : I → Finset I
  sub : ∀ i ∈ S, W i ⊆ fibre y S (y i)
  count : ∀ i ∈ S, (W i).card = w+1
  mem : ∀ i ∈ S, i ∈ W i ∧ c (y i) ∈ W i

theorem samples (h : Thick y S (B+1)) (hw : 0 < w) (hw' : w ≤ B)
    (hp : (fibre y S w).Nonempty) : Nonempty (Samples y w B S) := by
  classical
  obtain ⟨p,hp⟩ := hp
  obtain ⟨hsp,hy⟩ := mem_filter.mp hp
  have hc := h p hsp
  rw [hy] at hc
  obtain ⟨P,hP,hP'⟩ := exists_subset_card_eq (show B ≤ (fibre y S w).card by omega)
  have chooseC (z : ℤ) : ∃ j, ∀ i ∈ S, y i = z → j ∈ fibre y S z := by
    by_cases he : (fibre y S z).Nonempty
    · exact ⟨he.choose,fun _ _ _ => he.choose_spec⟩
    exact ⟨p,fun i hi hi' => (he ⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩).elim⟩
  choose c hC using chooseC
  have chooseW (i : I) : ∃ T : Finset I, i ∈ S → T ⊆ fibre y S (y i) ∧
      T.card = w+1 ∧ i ∈ T ∧ c (y i) ∈ T := by
    by_cases hi : i ∈ S
    · have ha : ({i,c (y i)} : Finset I) ⊆ fibre y S (y i) :=
        insert_subset (mem_filter.mpr ⟨hi,rfl⟩) (singleton_subset_iff.mpr (hC _ _ hi rfl))
      obtain ⟨T,ht,hs,he⟩ := exists_subsuperset_card_eq ha
        ((card_insert_le ..).trans (by simp; omega : _ ≤ w+1)) ((Nat.succ_le_succ hw').trans (h i hi))
      exact ⟨T,fun _ => ⟨hs,he,ht (by simp),ht (by simp)⟩⟩
    exact ⟨∅,fun hi' => (hi hi').elim⟩
  choose W hW using chooseW
  exact ⟨⟨p,hsp,hy,P,hP,hP',c,W,fun i hi => (hW i hi).1,fun i hi => (hW i hi).2.1,
    fun i hi => (hW i hi).2.2⟩⟩

namespace Samples
variable (s : Samples y w B S)
def localSet (i : I) := insert i (insert s.pivot (s.P ∪ s.W i))

theorem local_sub {i : I} (hi : i ∈ S) : s.localSet i ⊆ S :=
  insert_subset hi (insert_subset s.hp (union_subset
    (s.hP.trans (filter_subset ..)) ((s.sub i hi).trans (filter_subset ..))))

theorem local_size (hw : w ≤ B) {i : I} (hi : i ∈ S) :
    (s.localSet i).card ≤ 2*B+3 := by
  unfold localSet
  have := card_union_le s.P (s.W i)
  rw [s.size,s.count i hi] at this
  exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by omega)))

def Good (α : ℤ →+ V) (D : ℕ) (v : I → V) (i : I) :=
  ∀ e : Switch I, Move y w e → e.used ⊆ s.localSet i → Near α D (delta v e)

theorem compare (hw' : w ≤ B) {v : I → V} {i : I}
    (hi : i ∈ S) (hy : (y i).natAbs ≤ B) (h : s.Good α D v i) :
    Near α (D+D) (v i - v (s.c (y i))) ∧
    Near α (B*(D+D)+D+B*D) (w • v i - y i • v s.pivot) ∧
    (y i = w → Near α D (v i - v s.pivot)) := by
  have hp : s.pivot ∈ s.localSet i := by simp [localSet]
  have hP : s.P ⊆ s.localSet i := by unfold localSet; grind
  have hW : s.W i ⊆ s.localSet i := by unfold localSet; grind
  have hv (j) (hj : j ∈ s.localSet i) (hz : y j = w) : Near α D (v j - v s.pivot) := by
    simpa [delta] using h ⟨{s.pivot},{j}⟩ (Or.inl ⟨_,_,s.yp,hz,rfl⟩)
      (by simp [used]; grind)
  have wi := (s.mem i hi).1
  have wc := (s.mem i hi).2
  refine ⟨?_,?_,hv _ (hW wi)⟩
  all_goals
    by_cases he : y i = w
    · have step (j) (hj : j ∈ s.W i) :=
        hv j (hW hj) ((mem_filter.mp (s.sub i hi hj)).2.trans he)
      first
      | simpa using (step i wi).sub (step _ wc)
      | rw [he,natCast_zsmul,← smul_sub]
        have hh := Near.sum (α := α) (D := D) (s.W i |>.erase i)
          (fun _ => v i - v s.pivot) (fun _ _ => step i wi)
        rw [sum_const,card_erase_of_mem wi,s.count i hi,Nat.add_sub_cancel] at hh
        exact hh.mono ((Nat.mul_le_mul_right D hw').trans (by omega))
    obtain ⟨P,hsub,hc⟩ := exists_subset_card_eq (hy.trans_eq s.size.symm)
    have py (j) (hj : j ∈ P) := (mem_filter.mp (s.hP (hsub hj))).2
    let a := if y i < 0 then -(∑ j ∈ P, v j) else ∑ j ∈ P, v j
    have ht (j) (hj : j ∈ s.W i) : Near α D ((∑ k ∈ s.W i, v k) - v j - a) := by
      let T := (s.W i).erase j
      have ty (k) (hk : k ∈ T) := (mem_filter.mp (s.sub i hi (mem_of_mem_erase hk))).2
      have hd : Disjoint T P :=
        disjoint_left.mpr fun k hk hk' => he ((ty k hk).symm.trans (py k hk'))
      let e : Switch I := if y i < 0 then ⟨∅,T ∪ P⟩ else ⟨P,T⟩
      have hm : Move y w e := Or.inr ⟨_,T,P,he,by
        rw [card_erase_of_mem hj,s.count i hi,Nat.add_sub_cancel],hc,ty,py,rfl⟩
      have hl : T ⊆ s.localSet i := (erase_subset ..).trans hW
      have hs := h e hm (by
        have : P ⊆ s.localSet i := hsub.trans hP
        unfold e; split <;> simp [used,hl,this])
      rw [← sum_erase_eq_sub hj]
      change Near α D (∑ k ∈ T, v k - a)
      unfold a
      unfold e at hs
      split <;> rename_i hz <;> simpa [hz,delta,sum_union hd] using hs
    have diff (j) (hj : j ∈ s.W i) : Near α (D+D) (v i - v j) := by
      convert (ht j hj).sub (ht i wi) using 1
      abel
  · exact diff _ wc
  · have h₁ := Near.sum _ (fun j => v i - v j)
      (fun j hj => diff j (mem_of_mem_erase (a := i) hj))
    rw [sum_sub_distrib,sum_const,card_erase_of_mem wi,s.count i hi,Nat.add_sub_cancel,
      sum_erase_eq_sub wi] at h₁
    have h₂ := Near.sum P (fun j => v j - v s.pivot)
      (fun j hj => hv _ (hP (hsub hj)) (py j hj))
    rw [sum_sub_distrib,sum_const,hc] at h₂
    have h₃ : Near α (B*D) (a - y i • v s.pivot) := by
      have h' := h₂.mono (Nat.mul_le_mul_right D hy)
      unfold a
      rw [← natCast_zsmul,Int.natCast_natAbs] at h'
      split
      next hz =>
        rw [abs_of_neg hz,neg_zsmul,sub_neg_eq_add] at h'
        obtain ⟨t,ht',ht''⟩ := h'
        exact ⟨-t,by rw [map_neg,← ht']; abel,by simpa⟩
      next hz => rwa [abs_of_nonneg (le_of_not_gt hz)] at h'
    convert ((h₁.mono (Nat.mul_le_mul_right _ hw')).add (ht i wi)).add h₃ using 1
    abel

end Samples
end UniformCount.Row
