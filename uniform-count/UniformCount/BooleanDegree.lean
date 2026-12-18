module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Degree bounds by iterated differences. Restriction to the sums of subsets
of a tuple gives a function of the Boolean positions. Summing with alternating
signs takes one difference for each position. -/

@[expose] public section

namespace UniformCount
open Finset

variable {A B R ι : Type} [AddCommMonoid A] [AddCommMonoid B] [CommRing R]

/-- A polynomial of degree at most d in the sense of finite differences. -/
def DiffDegree : ℕ → (A → R) → Prop
  | 0, f => ∀ x y, f (x + y) = f x
  | n + 1, f => ∀ y, DiffDegree n (fun x => f (x + y) - f x)

namespace DiffDegree
variable {f g : A → R} {m n : ℕ}

theorem const (n : ℕ) (c : R) : DiffDegree n (fun _ : A => c) := by
  induction n generalizing c with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact fun _ => ih _

theorem add (hf : DiffDegree n f) (hg : DiffDegree n g) :
    DiffDegree n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => intro x y; dsimp; rw [hf x y, hg x y]
  | succ n ih =>
    intro y
    simp only [add_sub_add_comm (f (_ + y)) (g (_ + y))]
    exact ih (hf y) (hg y)

theorem neg (hf : DiffDegree n f) : DiffDegree n (fun x => -f x) := by
  induction n generalizing f with
  | zero => intro x y; dsimp; rw [hf x y]
  | succ n ih =>
    intro y
    simpa only [neg_sub_neg, neg_sub] using ih (hf y)

theorem sub (hf : DiffDegree n f) (hg : DiffDegree n g) :
    DiffDegree n (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem shift (hf : DiffDegree n f) (z : A) : DiffDegree n (fun x => f (x + z)) := by
  induction n generalizing f with
  | zero => intro x y; dsimp; rw [add_right_comm, hf _ y]
  | succ n ih =>
    intro y
    simp only [add_right_comm _ y z]
    exact ih (hf y)

theorem comp (hf : DiffDegree n f) (l : B →+ A) : DiffDegree n (fun x => f (l x)) := by
  induction n generalizing f with
  | zero => intro x y; dsimp; rw [map_add, hf _ _]
  | succ n ih =>
    intro y
    simp only [map_add]
    exact ih (hf (l y))

theorem descend (l : A →+ B) (hl : Function.Surjective l) (f : B → R)
    (h : DiffDegree n (fun x => f (l x))) : DiffDegree n f := by
  induction n generalizing f with
  | zero =>
    intro x y
    obtain ⟨u, rfl⟩ := hl x
    obtain ⟨v, rfl⟩ := hl y
    rw [← map_add]; exact h u v
  | succ n ih =>
    intro y
    obtain ⟨v, rfl⟩ := hl y
    apply ih
    simpa only [map_add] using h v

theorem mono (hf : DiffDegree m f) (h : m ≤ n) : DiffDegree n f := by
  induction n, h using Nat.le_induction generalizing f with
  | base => exact hf
  | succ n h ih =>
    intro y
    exact ih ((hf.shift y).sub hf)

theorem mul (hf : DiffDegree m f) (hg : DiffDegree n g) :
    DiffDegree (m + n) (fun x => f x * g x) := by
  induction m generalizing n f g with
  | zero =>
    rw [zero_add]
    induction n generalizing g with
    | zero => intro x y; dsimp; rw [hf x y, hg x y]
    | succ n ih =>
      intro y
      simp only [hf _ y, ← mul_sub]
      exact ih (hg y)
  | succ m ih =>
    induction n generalizing f g with
    | zero =>
      intro y
      simp only [hg _ y, ← sub_mul]
      exact ih (hf y) hg
    | succ n ih' =>
      rw [Nat.add_succ]
      intro y
      have h₁ := ih (hf y) (hg.shift y)
      have h₂ := ih' hf (hg y)
      rw [show m + (n+1) = m+1+n by omega] at h₁
      convert h₁.add h₂ using 1
      funext x
      ring

theorem pow (hf : DiffDegree m f) (n : ℕ) : DiffDegree (m * n) (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _ _
  | succ n ih => simp only [Nat.mul_succ, pow_succ]; exact ih.mul hf

theorem linear (l : A →+ R) : DiffDegree 1 (fun x => l x) := by
  intro y x z
  simp only [map_add, add_sub_cancel_left]

theorem alternating (hf : DiffDegree n f) (a : ι → A) (S : Finset ι) (h : n < S.card) :
    ∑ t ∈ S.powerset, (-1 : R)^t.card * f (∑ i ∈ t, a i) = 0 := by
  classical
  induction S using Finset.induction_on generalizing n f with
  | empty => simp at h
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    rw [sum_powerset_insert hi, ← sum_add_distrib]
    let g := fun x => f x - f (x + a i)
    have hg : ∑ t ∈ S.powerset, (-1 : R)^t.card * g (∑ j ∈ t, a j) = 0 := by
      cases n with
      | zero => simp [g, hf _ (a i)]
      | succ n =>
        have hg' : DiffDegree n g := by simpa only [neg_sub, g] using (hf (a i)).neg
        exact ih hg' (by omega)
    refine Eq.trans (sum_congr rfl ?_) hg
    intro t ht
    have hit : i ∉ t := fun h => hi (mem_powerset.mp ht h)
    rw [card_insert_of_notMem hit, sum_insert hit, pow_succ, add_comm (a i)]
    unfold g
    ring

end DiffDegree

end UniformCount
