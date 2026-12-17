module

public import EvenCubes.Definitions
public import EvenCubes.Sieve

/-! # Hole budget at multiples of six

We count the three kinds of holes together. Including zero in the
even multiples of three gives an exact complementary count. -/

@[expose] public section
namespace EvenCubes.Midpoint
open Finset

def candidates (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter fun y => y % 2 = 1 ∧ ¬3 ∣ y ∧ 2*y ≤ n

def other (n : ℕ) : Finset ℕ :=
  (range n).filter fun x => ¬(x % 2 = 1 ∧ ¬3 ∣ x)

variable {n : ℕ} {A : Finset ℕ}

theorem card_other (hn : 6 ∣ n) : 3 * #(other n) = 2*n := by
  obtain ⟨k,rfl⟩ := hn
  have hp : Function.Periodic (fun x : ℕ => ¬(x % 2 = 1 ∧ ¬3 ∣ x)) 6 := by
    intro x
    apply propext
    dsimp
    omega
  have he : #(other 6) = 4 := by decide
  unfold other at *
  rw [count_periods _ _ _ hp,he]
  omega

/-- The midpoint n/2 is a multiple of three, so reflection has no
fixed points among the occupied odd nonmultiples of three. -/
theorem candidates_double (hn : 6 ∣ n) (hA : Symmetric n A) :
    #(A.filter fun y => y % 2 = 1 ∧ ¬3 ∣ y) = 2 * #(candidates n A) := by
  let S := A.filter fun y => y % 2 = 1 ∧ ¬3 ∣ y
  have he : S.filter (fun y => 2*y ≤ n) = candidates n A := by
    ext
    simp [S,candidates,and_assoc]
  have hf : #(S.filter fun y => ¬2*y ≤ n) = #(candidates n A) := by
    refine card_bij' (fun y _ => n-y) (fun y _ => n-y) ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨⟨ha,ho,h3⟩,hgt⟩ : (y ∈ A ∧ y % 2 = 1 ∧ ¬3 ∣ y) ∧ ¬2*y ≤ n :=
        by simpa [S] using hy
      obtain ⟨_,hyn,hr⟩ := hA y ha
      exact mem_filter.mpr ⟨hr,by omega⟩
    · intro y hy
      obtain ⟨ha,ho,h3,hle⟩ := mem_filter.mp hy
      obtain ⟨_,hyn,hr⟩ := hA y ha
      have hyne : 2*y ≠ n := by
        intro he
        obtain ⟨k,hk⟩ := hn
        exact h3 ⟨k,by omega⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,by omega⟩,by omega⟩
    · intro y hy
      exact Nat.sub_sub_self (hA y (mem_filter.mp (mem_filter.mp hy).1).1).2.1.le
    · intro y hy
      exact Nat.sub_sub_self (hA y (mem_filter.mp hy).1).2.1.le
  rw [← card_filter_add_card_filter_not (s := S) (fun y => 2*y ≤ n),he,hf,two_mul]

theorem budget (hn : 6 ∣ n) (hA : Symmetric n A) {ε : ℝ}
    (hd : (2/3+ε) * (n : ℝ) ≤ #A) :
    (#(other n \ A) : ℝ) ≤ 2 * #(candidates n A) - ε*n := by
  have he : other n ∩ A = A.filter fun y => ¬(y % 2 = 1 ∧ ¬3 ∣ y) := by
    ext x
    simp only [other,mem_inter,mem_filter,mem_range]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(hA _ h.1).2.1,h.2⟩,h.1⟩⟩
  have h := card_sdiff_add_card_inter (other n) A
  rw [he] at h
  have h' := card_filter_add_card_filter_not (s := A) (fun y => y % 2 = 1 ∧ ¬3 ∣ y)
  rw [candidates_double hn hA] at h'
  have h6 := card_other hn
  have heq : (3 : ℝ) * (#(other n \ A) + (#A : ℝ)) = 2*n + 6 * #(candidates n A) := by
    exact_mod_cast (show 3 * (#(other n \ A) + #A) = 2*n + 6 * #(candidates n A) by omega)
  linarith

end EvenCubes.Midpoint
