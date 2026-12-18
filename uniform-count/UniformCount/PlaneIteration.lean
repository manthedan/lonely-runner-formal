module

public import UniformCount.PlaneTest

/-! Simultaneous pools. After a failed attempt restart on a smaller
span, paying the endpoints of all earlier pools of that attempt. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Row

variable {I P G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [DecidableEq P] [AddCommGroup G] [Finite G]
  {R D n B d t b J X N : ℕ} [NeZero n] {y : I → XY} {tag : P → I} {S : Finset P}

def Pools (a : P → G) (H : AddSubgroup G) (S : Finset P) (t N : ℕ) :=
  ∃ W : Fin N → Finset P, Pairwise (Function.onFun Disjoint W) ∧
    ∀ j, W j ⊆ S ∧ (W j).card ≤ t ∧ Pool a H (W j)

omit [Fintype I] [DecidableEq I] [Nonempty I] [Finite G] in
theorem repeat_tests (a : P → G) (H : AddSubgroup G) (Q : Finset P → Prop)
    (h : ∀ U ⊆ S, S.card ≤ U.card + N*t →
      (∃ W ⊆ U, W.card ≤ t ∧ Pool a H W) ∨
      ∃ W ⊆ U, U.card ≤ W.card + 2*t ∧ Q W) :
    Pools a H S t N ∨ ∃ U ⊆ S, S.card ≤ U.card + (N+2)*t ∧ Q U := by
  induction N generalizing S with
  | zero => exact Or.inl ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ N ih =>
    rcases h S Subset.rfl (by omega) with ⟨W,hw,hc,hp⟩ | ⟨W,hw,hc,hp⟩
    · have loss := card_le_card_sdiff_add_card (s := S) (t := W)
      rcases ih (S := S \ W) (fun U hu hl => h U (hu.trans sdiff_subset)
          (by rw [Nat.succ_mul]; omega)) with ⟨V,hd,hv⟩ | ⟨U,hu,hl,hq⟩
      · left
        refine ⟨Fin.cons W V,?_,?_⟩
        · intro i j hij
          cases i using Fin.cases <;> cases j using Fin.cases <;>
            simp only [Function.onFun, Fin.cons_zero,Fin.cons_succ]
          · exact (hij rfl).elim
          · exact disjoint_sdiff.mono_right (hv _).1
          · exact (disjoint_sdiff.mono_right (hv _).1).symm
          exact hd (fun h => hij (congrArg Fin.succ h))
        intro j
        cases j using Fin.cases with
        | zero => exact ⟨hw,hc,hp⟩
        | succ j => exact ⟨(hv j).1.trans sdiff_subset,(hv j).2⟩
      exact Or.inr ⟨U,hu.trans sdiff_subset,by rw [show N+1+2 = (N+2)+1 by omega,Nat.succ_mul]; omega,hq⟩
    exact Or.inr ⟨W,hw,hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _),hp⟩

def allowance (J b B N t : ℕ) := J*(b*B)*((N+2)*t)

namespace Frame
variable (f : Frame y R d)
include f

set_option maxHeartbeats 800000 in
theorem iterate (F : Cube n →+ ZMod n × ZMod n) (hf : Nat.card F.ker ≤ B*n)
    (a : P → G) (π : G →+ Cube n)
    (ha : ∀ p ∈ S, F (π (a p)) = reduceXY n (y (tag p)))
    (hcap : Nat.card (spanMoves S a (y ∘ tag) R) ≤ b*B*n)
    (htor : ∀ x ∈ spanMoves S a (y ∘ tag) R, π x = 0 → b • x = 0)
    (hb : Budget n t b B J R ((X+1)*charge (Fintype.card I) R) D)
    (hx : S.card ≤ X*n)
    (hrest : ∀ U ⊆ S, S.card ≤ U.card+allowance J b B N t →
      (∀ i, R ≤ (U.filter fun p => tag p = i).card) ∧
      n < J * Nat.card (spanMoves U a (y ∘ tag) R)) :
    ∃ U ⊆ S, S.card ≤ U.card+allowance J b B N t ∧
      (Pools a (spanMoves U a (y ∘ tag) R) U t N ∨ Third F (π ∘ a) U (height B D R d)) := by
  let K (U) := spanMoves U a (y ∘ tag) R
  let M := J*(b*B)
  let c := (N+2)*t
  have hπ := span_le S a (y ∘ tag) R (F.comp π) (reduceXY n) ha
  unfold allowance at *
  suffices aux : ∀ j ≤ M, ∀ T ⊆ S, S.card ≤ T.card+(M-j)*c → J*Nat.card (K T) ≤ j*n →
      ∃ U ⊆ S, S.card ≤ U.card+M*c ∧ (Pools a (K U) U t N ∨ Third F (π ∘ a) U (height B D R d)) by
    apply aux M le_rfl S Subset.rfl (by simp)
    unfold M; rw [mul_assoc]; exact Nat.mul_le_mul_left _ hcap
  intro j
  induction j with
  | zero =>
    intro _ T ht hl h
    simp only [Nat.sub_zero] at hl
    have h' : n < J * Nat.card (K T) := (hrest T ht hl).2
    omega
  | succ j ih =>
    intro hj T ht hl h
    have spend {U : Finset P} (hu : T.card ≤ U.card+c) :
        S.card ≤ U.card+(M-j)*c := by
      rw [show M-j = M-(j+1)+1 by omega,Nat.succ_mul]; omega
    have cap {U : Finset P} (hu : T.card ≤ U.card+c) : S.card ≤ U.card+M*c :=
      (spend hu).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _)
    have hsub : K T ≤ K S := span_mono a ht
    rcases repeat_tests (N := N) (t := t) (S := T) a (K T)
        (fun U => Exit F a π (y ∘ tag) R (K T) U (height B D R d)) (by
      intro U hu hU
      exact f.test F hf a π (fun p hp => ha _ (ht (hu hp))) (K T) (span_mono a hu)
        ((AddSubgroup.card_le_of_le hsub).trans hcap) (fun _ h => hπ (hsub h))
        (fun _ h => htor _ (hsub h)) hb ((card_le_card (hu.trans ht)).trans hx)
        (fun W hw hl => hrest W ((hw.trans hu).trans ht) (cap (by unfold c; rw [Nat.add_mul]; omega))))
      with hp | ⟨U,hu,hcost,hout⟩
    · exact ⟨T,ht,cap (by omega),Or.inl hp⟩
    have hbig : n < J * Nat.card (K U) := (hrest U (hu.trans ht) (cap hcost)).2
    rcases hout with hhalf | hthird
    · have hm : 2*Nat.card (K U) ≤ Nat.card (K T) := hhalf
      have hh := Nat.mul_le_mul_left J hm
      rw [mul_left_comm] at hh
      rw [Nat.succ_mul] at h
      exact ih (by omega) U (hu.trans ht) (spend hcost) (by omega)
    exact ⟨U,hu.trans ht,cap hcost,Or.inr hthird⟩

end Frame
end UniformCount.Columns
