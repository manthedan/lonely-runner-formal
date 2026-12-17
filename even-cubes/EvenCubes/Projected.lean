module

public import EvenCubes.Order
public import EvenCubes.Cyclic

/-! # Profiles tested on a quotient

The row order g governs doubling and Kneser's theorem. The projection
π to order d specifies which primes are actually used by removal. -/

@[expose] public section
namespace EvenCubes
open Finset
open scoped Pointwise

variable {g d : ℕ} {S : Finset (ZMod g)} {f : ZMod g → ℝ}

structure Projected (π : ZMod g →+* ZMod d) (S : Finset (ZMod g))
    (f : ZMod g → ℝ) : Prop extends Profile S f where
  test : ∀ i ∈ S, ∀ j ∈ S, i + j ∈ S → IsCoprime (π i) (π j) → f i + f j + f (i+j) ≤ 1

variable {π : ZMod g →+* ZMod d}

theorem Projected.unit (P : Projected π S f) {i j : ZMod g} (hu : IsUnit (π i))
    (hi : i ∈ S) (hj : j ∈ S) (hk : i+j ∈ S) : f i + f j + f (i+j) ≤ 1 := by
  obtain ⟨r,hr⟩ := hu.exists_left_inv
  exact P.test i hi j hj hk ⟨r,0,by simp [hr]⟩

theorem Projected.unit_admissible (P : Projected π S f) {u : ZMod g} (hu : IsUnit (π u)) :
    Admissible S f u := by
  intro i hi hj hk
  apply P.test i hi _ hj hk
  obtain ⟨r,hr⟩ := hu.exists_left_inv
  exact ⟨-r,r,by rw [map_add,mul_add,hr,neg_mul]; ring⟩

variable [NeZero g]

theorem Projected.free (P : Projected π S f) (hg : Odd g)
    (hm : (g : ℝ)/3 < ∑ i, f i) {V : Finset (ZMod g)}
    (hs : V ⊆ S) (hu : ∀ i ∈ V, IsUnit (π i)) : Disjoint (V + V) V := by
  have hz (u : ZMod g) (h : u ∈ V) : ∑ i, defect f u i ≤ 0 * (g : ℝ) := by
    rw [zero_mul]
    apply sum_nonpos
    intro i _
    refine max_le ?_ le_rfl
    by_cases hi : 0 < f i
    · by_cases hk : 0 < f (i+u)
      · have h' := P.unit (hu u h) (hs h) (P.support _ hi) (by rw [add_comm]; exact P.support _ hk)
        rw [add_comm u i] at h'
        linarith [P.nonneg u]
      · linarith [P.le_one i]
    · linarith [P.le_one (i+u)]
  refine disjoint_left.mpr fun _ hx hk => ?_
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp hx
  exact P.excludes hg (κ := 0) (by linarith) (P.unit_admissible (hu i hi)) (P.unit_admissible (hu j hj))
    (P.unit_admissible (hu _ hk)) (hz i hi) (hz j hj) (hz _ hk)

open Cyclic

/-- A row modulus with no small prime factor needs no matching correction. -/
theorem project_rows {m k : ℕ} [NeZero k] {Z : Finset ℕ} {κ : ℝ}
    (hm : m = g*k) (hs : Symmetric m Z) (ht : testedPairs m d Z = ∅)
    (hκ : 0 < κ) (hk : ∀ q : ℕ, q ∣ k → κ*q ≤ 1 → q ≤ 1)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (hneg : ∀ i, f (-i) = f i)
    (ho : ∀ i, 0 < f i → (f i + κ) * k ≤ #(Z.filter fun v : ℕ => (v : ZMod g) = i)) :
    Projected π (Z.image (Nat.cast : ℕ → ZMod g)) f := by
  have : NeZero m := ⟨by rw [hm]; exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have bound (i : ZMod g) (hi : 0 < f i) :
      (f i + κ) * Fintype.card (ZMod k) ≤ #(row k Z i) := by
    rw [ZMod.card, row_card hm hs]
    exact ho i hi
  let S := Z.image (Nat.cast : ℕ → ZMod g)
  have sup (i : ZMod g) (hi : 0 < f i) : i ∈ S := by
    apply (row_nonempty k).mpr
    exact card_pos.mp (Nat.cast_pos.mp ((mul_pos (add_pos hi hκ) (by positivity)).trans_le
      (bound i hi)))
  suffices test : ∀ i ∈ S, ∀ j ∈ S, i+j ∈ S → IsCoprime (π i) (π j) →
      f i + f j + f (i+j) ≤ 1 from
    ⟨⟨h0,h1,hneg,sup,fun i hi j hj h c => test i hi j hj h (c.map π)⟩,test⟩
  intro i hi j hj hij hcop
  obtain ⟨c,hc⟩ := row_disjoint_map π hm hs ht hcop
  have ha := (row_nonempty k).mp hi
  have hb := (row_nonempty k).mp hj
  have hout := add_nonempty.mpr ⟨(row_nonempty k).mp hij, singleton_nonempty c⟩
  refine row_profile_small ha hb hout hc hκ.le (bound i) (bound j)
    (by rw [card_add_singleton]; exact bound _) (.inr (.inr (.inr ?_)))
  by_contra! hbig
  obtain ⟨q,a,b,c,hq,ha',hb',hc',hsmall,horder,_,_,_,hle⟩ :=
    row_kneser ha hb hout hc hκ hbig
  rw [ZMod.card] at horder
  have := hk q ⟨_,horder⟩ hsmall
  omega

end EvenCubes
