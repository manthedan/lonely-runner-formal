module

public import UniformCount.SlotCount
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In a plane containing two different nonzero global parities, all
four intrinsic parities remain distinct in space. Consequently one
can halve in that plane whenever one can halve in space. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {g : (I → ℤ) → ParityVector 3}
  {z : I → I → ℤ}

theorem ExactParity.sum_color (hg : ExactParity y g) {b c} (hb : g b ≠ 0) (hc : g c ≠ 0)
    (he : g b ≠ g c) : g (b+c) ≠ 0 ∧ g (b+c) ≠ g b ∧ g (b+c) ≠ g c := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · obtain ⟨d,hd⟩ := hg.even _ h
    exact he (hg.2 _ _ d (by rwa [map_add] at hd))
  · obtain ⟨d,hd⟩ := hg.same _ _ h
    apply hc; rw [← hg.1.1]
    apply hg.2 _ _ (d-b)
    rw [map_sub,sub_add_sub_comm,hd,map_add,map_zero]
    abel
  obtain ⟨d,hd⟩ := hg.same _ _ h
  apply hb; rw [← hg.1.1]
  apply hg.2 _ _ (d-c)
  rw [map_sub,sub_add_sub_comm,hd,map_add,map_zero]
  abel

namespace Slots
variable (H : Slots y g z)
include H

def lift (z : I → I → ℤ) (S : Finset I) := eval (fun k : S => z k)

theorem lift_eq (S : Finset I) (b) :
    eval y (lift z S b) = eval (fun k : S => y k) b := by
  change eval y (∑ k : S, b k • z k) = ∑ k : S, b k • y k
  simp only [map_sum,map_zsmul,H.hz]

theorem plane_halves (S : Finset I) (a : XYZ) (ha : a ≠ 0)
    (hp : ∀ i ∈ S, ∑ l, a l*y i l = 0) (j k : S)
    (hj : g (z j) ≠ 0) (hk : g (z k) ≠ 0) (hne : g (z j) ≠ g (z k)) :
    Halves (fun i : S => y i) (g ∘ lift z S) := by
  classical
  let v (i : S) := y i
  let u := g ∘ lift z S
  obtain ⟨f,hf⟩ := colors_plane (y := v) a ha fun i => hp i i.property
  have same (b c) (e : f b = f c) : u b = u c := by
    obtain ⟨d,hd⟩ := hf.2 _ _ e
    apply H.hg.2 _ _ (lift z S d)
    rw [H.lift_eq,H.lift_eq,H.lift_eq]
    funext l; simpa [two_mul] using hd l
  let d (i : S) : S → ℤ := Pi.single i 1
  have h (i : S) : lift z S (d i) = z i := by simp [lift,d,eval,Pi.single_apply]
  obtain ⟨h0,h1,h2⟩ := H.hg.sum_color hj hk hne
  let T := ({0,d j,d k,d j+d k} : Finset (S → ℤ))
  have ht : (T.image u).card = 4 := by
    simp [T,u,h,H.hg.1.1,hj.symm,hk.symm,hne,h0.symm,h1.symm,h2.symm]
  have inj : Set.InjOn u T := by
    apply card_image_iff.mp
    have le : T.card ≤ 4 := by
      unfold T
      have := card_insert_le (0 : S → ℤ) {d j,d k,d j+d k}
      have := card_insert_le (d j) {d k,d j+d k}
      have := card_insert_le (d k) {d j+d k}
      rw [card_singleton] at this
      omega
    exact le_antisymm card_image_le (le.trans ht.ge)
  have finj : Set.InjOn f T := fun _ hb _ hc e => inj hb hc (same _ _ e)
  have full : (T.image f).card = Fintype.card (ParityVector 2) := by
    rw [card_image_iff.mpr finj,← card_image_iff.mpr inj,ht]
    simp [ParityVector,ZMod.card]
  have rep (b) : ∃ c ∈ T, f c = f b := mem_image.mp (by rw [eq_univ_of_card _ full]; simp)
  refine ⟨by simp [H.hg.1.1],fun b c e => hf.2 _ _ ?_⟩
  obtain ⟨b',hb,eb⟩ := rep b
  obtain ⟨c',hc,ec⟩ := rep c
  exact eb.symm.trans ((congrArg f (inj hb hc ((same _ _ eb).trans (e.trans (same _ _ ec).symm)))).trans ec)


theorem ray_in_planes (i : I) :
    ∃ b, Ray y i b ∧ g b ≠ 0 ∧ ∀ S : Finset I, i ∈ S →
      Halves (fun j : S => y j) (g ∘ lift z S) →
      ∃ c, eval (fun j : S => y j) c = eval y b := by
  classical
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (H.hn i)
  let P (b : I → ℤ) := ∀ S : Finset I, i ∈ S →
    Halves (fun j : S => y j) (g ∘ lift z S) →
    ∃ c, eval (fun j : S => y j) c = eval y b
  have start : P (z i) := by
    intro S hi _
    exact ⟨Pi.single ⟨i,hi⟩ 1,by rw [H.hz]; simp [eval,Pi.single_apply]⟩
  have ex : ∃ d : ℕ, ∃ b, Ray y i b ∧ P b ∧ (eval y b k).natAbs = d :=
    ⟨_,_,H.ray i,start,rfl⟩
  obtain ⟨b,hb,hp,hd⟩ := Nat.find_spec ex
  refine ⟨b,hb,fun he => ?_,hp⟩
  obtain ⟨d,h2⟩ := H.hg.even b he
  have hpd : P d := by
    intro S hi hf
    obtain ⟨c,hc⟩ := hp S hi hf
    have eq : g (lift z S c) = g b := H.hg.2 _ _ b (by rw [H.lift_eq,hc])
    obtain ⟨a,ha⟩ := hf.2 c 0 ((eq.trans he).trans hf.1.symm)
    refine ⟨a,?_⟩
    funext l
    have hh := ha l
    rw [hc,← h2,map_zero,Pi.zero_apply,add_zero,Pi.add_apply] at hh
    omega
  obtain ⟨r,hr,hr',hv⟩ := hb
  have half : Ray y i d := by
    refine ⟨r/2,by positivity,by linarith,fun l => ?_⟩
    have hh : (eval y d l:ℝ) + eval y d l = eval y b l := by
      exact_mod_cast (show eval y d l + eval y d l = eval y b l from congrFun h2 l)
    linarith [hv l]
  have nz : eval y b k ≠ 0 := by
    have h1 : (y i k:ℝ) ≠ 0 := by exact_mod_cast (show y i k ≠ 0 from hk)
    exact_mod_cast (hv k).symm ▸ (mul_ne_zero hr.ne' h1)
  have := Nat.find_min' ex ⟨d,half,hpd,rfl⟩
  have hh : eval y d k + eval y d k = eval y b k := congrFun h2 k
  omega

theorem missing (i : I) :
    ∃ p : ParityVector 3, p ≠ 0 ∧ ∀ j, i ≠ j → p ≠ g (z j) := by
  classical
  by_contra! h
  obtain ⟨b,hb,h0,hin⟩ := H.ray_in_planes i
  obtain ⟨j,hij,he⟩ := h (g b) h0
  obtain ⟨c,hc,hc0,hne⟩ := H.hg.1.between (H.apart i j hij) hb (H.ray j) he
  obtain ⟨k,_,hk⟩ := h (g c) hc0
  obtain ⟨S,_,hi,hj,flat,has,_⟩ := H.partners hij hc.counts
  let l : S := ⟨i,hi⟩
  let m : S := ⟨j,hj⟩
  let a := normal (y i) (y j)
  have na := normal_ne (H.apart i j hij)
  have hg := H.plane_halves S a na flat m ⟨k,has k hk⟩ (he ▸ h0) (hk ▸ hc0)
    (by change g (z j) ≠ g (z k); rw [← hk,← he]; exact hne.symm)
  obtain ⟨r,hr⟩ := hin S hi hg
  let v (n : S) := y n
  let d (n : S) := if n = l then r else Pi.single n (1:ℤ)
  have ray (n : S) : Ray v n (d n) := by
    by_cases e : n = l
    · subst n; simpa only [Ray,d,ite_true,hr,v,l] using hb
    refine ⟨1,one_pos,le_rfl,?_⟩
    have hval : eval v (d n) = v n := by simp [d,e,eval,Pi.single_apply]
    simp [hval]
  have ne : l ≠ m := fun e => hij (congrArg Subtype.val e)
  have eq : (g ∘ lift z S) (d l) = (g ∘ lift z S) (d m) := by
    have eq1 : g (lift z S r) = g b := H.hg.2 _ _ b (by rw [H.lift_eq,hr])
    simpa [d,Function.comp_apply,ne.symm,lift,eval,Pi.single_apply,m] using eq1.trans he
  exact (H.hv.restrict S).no_pair (H.apart.restrict S) hg ray ne eq
    (plane_pair (H.apart.restrict S) a na (fun u => flat _ u.property) ne)

end Slots

theorem Vertex.eight_pair (h : Vertex y) (hi : Function.Injective y) (hn : ∀ i, y i ≠ 0)
    (hc : Fintype.card I = 8) :
    ∃ i j, i ≠ j ∧ ∃ b, eval y b + eval y b = y i + y j := by
  classical
  obtain ⟨g,h0,hh,hg⟩ := colors y
  let z (i : I) : I → ℤ := Pi.single i 1
  have H : Slots y g z := ⟨h,hn,hi,⟨⟨h0,hh⟩,hg⟩,by intro i; simp [z,eval,Pi.single_apply]⟩
  by_contra! hf
  have inj : Function.Injective (g ∘ z) := by
    intro i j he
    by_contra hn
    obtain ⟨b,hb⟩ := H.mid (i := i) (j := j) he
    exact hf i j hn b hb
  have full : univ.image (g ∘ z) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injective _ inj,card_univ,hc]
    simp [ParityVector,ZMod.card]
  have hit (p) : ∃ i, g (z i) = p := by
    obtain ⟨i,_,he⟩ := mem_image.mp (show p ∈ univ.image (g ∘ z) by rw [full]; simp)
    exact ⟨i,he⟩
  obtain ⟨i,hi⟩ := hit 0
  obtain ⟨p,hp,ho⟩ := H.missing i
  obtain ⟨j,hj⟩ := hit p
  exact ho j (fun e => hp (hj.symm.trans (e ▸ hi))) hj.symm

end UniformCount.Columns
