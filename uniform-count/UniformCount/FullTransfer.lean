module

public import UniformCount.SupportedTransfer
public import UniformCount.ClassSplit
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Full-rank limit, including varying cyclic orders. With a fixed
height and kernel bound the possible column labels form a finite set.
The finite mesh absorbs the loss from exceptional lifts. -/

public section
namespace UniformCount.Columns
open Finset

theorem bounded_image {V W : Type} [AddCommGroup V] [AddCommGroup W] [Finite V]
    [DecidableEq W] (F : V →+ W) (S : Finset V) (T : Finset W)
    (h : ∀ x ∈ S, F x ∈ T) : S.card ≤ T.card * Nat.card F.ker := by
  classical
  rw [card_eq_sum_card_fiberwise (f := F) (t := T) (fun _ hx => h _ hx),← smul_eq_mul]
  apply sum_le_card_nsmul
  intro w _
  let U := S.filter fun x => F x = w
  rcases U.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · change U.card ≤ _; simp [he]
  have mem (u : U) : u.val-x ∈ F.ker := AddMonoidHom.mem_ker.mpr (by
    rw [map_sub,(mem_filter.mp u.property).2,(mem_filter.mp hx).2,sub_self])
  have hle := Nat.card_le_card_of_injective (fun u : U => (⟨_,mem u⟩ : F.ker))
    (fun _ _ he => Subtype.ext (sub_left_injective (congrArg (fun t : F.ker => t.val) he)))
  rwa [Nat.card_eq_fintype_card (α := U),Fintype.card_coe] at hle

theorem prepared {P G V : Type} [AddCommGroup G] [Finite G] [AddCommGroup V]
    [DecidableEq V] {q b : ℕ} (S : Finset P) (a : P → G) {ι : ZMod q →+ G}
    (π : G →+ V) (he : π.ker = ι.range) (m : ℕ) (hb : 0 < b)
    (h : (S.image (π ∘ a)).card ≤ b) :
    let I := Fin b × Fin (m-1).factorial
    ∃ (C : I → Finset P) (g : I → G), Pairwise (Function.onFun Disjoint C) ∧
      (∀ i, C i ⊆ S) ∧ S.card ≤ (∑ i, (C i).card) + b*(2*m) ∧
      (∀ i, ∀ p ∈ C i, π (a p) = π (g i)) ∧ ∀ i, Ready m a (C i) (g i) := by
  classical
  intro I
  obtain ⟨U,hd,hs,hcard,hv⟩ := partition S (π ∘ a) hb h
  choose C g hC using fun i => prepare (U i) a π he m (hv i)
  refine ⟨fun i => C i.1 i.2,fun i => g i.1 i.2,?_,
    fun i => ((hC i.1).2.1 i.2).trans (hs i.1),?_,
    fun i => (hC i.1).2.2.2.1 i.2,fun i => (hC i.1).2.2.2.2 i.2⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ hne
    by_cases heq : i = k
    · subst k; exact (hC i).1 (fun h => hne (Prod.ext rfl h))
    exact (hd heq).mono ((hC i).2.1 j) ((hC k).2.1 l)
  · rw [← hcard,Fintype.sum_prod_type]
    simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => (hC i).2.2.1)

set_option maxHeartbeats 600000 in
theorem full_transfer {m : ℕ} (hm : 1 ≤ m) (sel : Selection m)
    (ε : ℝ) (hε : 0 < ε) (B X : ℕ) (hB : 0 < B) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P G V W : Type) [DecidableEq P] [AddCommGroup G] [Finite G]
      [AddCommGroup V] [Finite V] [AddCommGroup W] (q : ℕ), m ≤ q →
      ∀ (a : P → G) (ι : ZMod q →+ G) (π : G →+ V),
      Function.Injective ι → π.ker = ι.range → (∀ v : V, n • v = 0) →
      ∀ A : Finset (ZMod q), A.card < m → 0 ∉ A →
      (∀ T : Finset P, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A) →
      ∀ S : Finset P, (m+2+ε)*n < (S.card:ℝ) → S.card ≤ X*n →
      ∀ (F : V →+ W) (l : (Fin 3 → ℤ) →+ W), Nat.card F.ker ≤ B →
      (∀ i ∈ S, ∃ y : Fin 3 → ℤ, F (π (a i)) = l y ∧ ∀ j, (y j).natAbs ≤ B) → False := by
  classical
  let T := Fintype.piFinset fun _ : Fin 3 => Icc (-(B:ℤ)) B
  have zero : (0 : Fin 3 → ℤ) ∈ T := Fintype.mem_piFinset.mpr fun _ => by simp
  let b := T.card * B
  have hb : 0 < b := Nat.mul_pos (card_pos.mpr ⟨_,zero⟩) hB
  let I := Fin b × Fin (m-1).factorial
  obtain ⟨K,w,hw⟩ := mesh I (ε/2) (by positivity) X
  choose N hN using fun (y : I → T) (u : I → Fin K) =>
    fixed_transfer (fun i => (y i).val) (w u) hm (Nat.factorial_pos B) sel
  let N' := univ.sup fun y => univ.sup (N y)
  obtain ⟨M,hM⟩ := exists_nat_gt ((b:ℝ)*(2*m)/(ε/2))
  refine ⟨N'+M+1,?_⟩
  intro n hn P G V W _ _ _ _ _ _ q hq a ι π hi he hv A hA h0 ha S hlen hs F l hF hl
  have height (p) (hp : p ∈ S) : ∃ y : T, F (π (a p)) = l y.val := by
    obtain ⟨y,hy,hbound⟩ := hl p hp
    exact ⟨⟨y,Fintype.mem_piFinset.mpr fun j => mem_Icc.mpr (by have := hbound j; omega)⟩,hy⟩
  have small : (S.image (π ∘ a)).card ≤ b := by
    apply (bounded_image F _ (T.image l) ?_).trans (Nat.mul_le_mul card_image_le hF)
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy⟩ := height p hp
    exact mem_image.mpr ⟨_,y.property,hy.symm⟩
  obtain ⟨C,g,hd,hsub,hmass,hg,hr⟩ := prepared S a π he m hb small
  have hsize : ((m:ℝ)+2+ε/2)*n < ∑ i, ((C i).card:ℝ) := by
    have h' : (S.card:ℝ) ≤ (∑ i, ((C i).card:ℝ)) + b*(2*(m:ℝ)) := by exact_mod_cast hmass
    have hM' : (M:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
    have h := ((div_lt_iff₀ (by positivity : 0 < ε/2)).mp hM).trans_le
      (mul_le_mul_of_nonneg_right hM' (by positivity))
    linarith
  obtain ⟨u,hu,hbig,hfit⟩ := hw n m (by omega) (fun i => (C i).card)
    (fun i => (card_le_card (hsub i)).trans hs) hsize
  have pick (i : I) : ∃ y : T, 0 < w u i → F (π (g i)) = l y.val := by
    by_cases h : 0 < w u i
    · have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
      obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
        ((mul_pos hn' h).trans_le (hfit i)))
      obtain ⟨y,hy⟩ := height p (hsub i hp)
      exact ⟨y,fun _ => by rwa [← hg i p hp]⟩
    exact ⟨⟨_,zero⟩,fun h' => (h h').elim⟩
  choose y hy using pick
  have hn' : N y u ≤ n := (le_sup (f := N y) (mem_univ u)).trans
    ((le_sup (f := fun y => univ.sup (N y)) (mem_univ y)).trans (show N' ≤ n by omega))
  apply hN y u n hn' hu hbig P G V W q hq a ι π hi he hv A hA h0 ha C hd hfit g hg hr F l _ hy
  intro v h
  have hdiv := (addOrderOf_dvd_natCard (⟨v,h⟩ : F.ker)).trans (Nat.dvd_factorial Nat.card_pos hF)
  exact congrArg (fun t : F.ker => t.val) (addOrderOf_dvd_iff_nsmul_eq_zero.mp hdiv)

end UniformCount.Columns
