module

public import UniformCount.BoundaryRun
public import UniformCount.PlaneLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Restoring the shortened part of the horizontal interval and
passing from the alternative mass bound to the packet inequality. -/

public section
namespace UniformCount.Levels
open Finset
variable {G : Type} [AddCommGroup G] [Finite G] {c x : G} {A : Finset G} {n : ℕ}

theorem grow (h0 : 0 ∉ A) (T : Finset G)
    (hx : x ∈ AddSubgroup.zmultiples c) (ht : x ∈ T)
    (hs : ∀ a ∈ T, ∀ i : ℕ, i ≤ n → a+i • c ∈ A) : T.card + n ≤ A.card := by
  classical
  induction n generalizing T with
  | zero =>
    simp only [Nat.add_zero]
    exact card_le_card fun a ha => by simpa using hs a ha 0 le_rfl
  | succ n ih =>
    have hsub : T ⊆ A := fun a ha => by simpa using hs a ha 0 (by omega)
    obtain ⟨i,hi,hout⟩ := first_gap (fun h => h0 (hsub h)) hx ht
    let U := insert (x+i • c+c) T
    have hu : ∀ a ∈ U, ∀ j : ℕ, j ≤ n → a+j • c ∈ A := by
      intro a ha j hj
      rcases mem_insert.mp ha with rfl|ha
      · simpa [succ_nsmul,add_assoc,add_comm c] using hs _ (hi i le_rfl) (j+1) (by omega)
      exact hs _ ha _ (by omega)
    have h := ih U (mem_insert_of_mem ht) hu
    rw [show U.card = T.card+1 from card_insert_of_notMem hout] at h
    omega

/-- A run in the horizontal subgroup and all shifts of T give at least
n new colors, whether or not T meets that subgroup. -/
theorem shortening (h0 : 0 ∉ A) (T : Finset G)
    (hx : x ∈ AddSubgroup.zmultiples c)
    (hr : ∀ i : ℕ, i < n → x + i • c ∈ A)
    (hs : ∀ a ∈ T, ∀ i : ℕ, i ≤ n → a+i • c ∈ A) : T.card + n ≤ A.card := by
  classical
  by_cases h : ∃ a ∈ T, a ∈ AddSubgroup.zmultiples c
  · obtain ⟨a,ha,hc⟩ := h
    exact grow h0 T hc ha hs
  have hsub : T ⊆ A := fun a ha => by simpa using hs a ha 0 (by omega)
  have le : n ≤ addOrderOf c := by
    obtain ⟨j,hj⟩ := forward ((AddSubgroup.zmultiples c).neg_mem hx)
    by_contra! hlt
    have h := hr (j % addOrderOf c) ((Nat.mod_lt _ (addOrderOf_pos c)).trans hlt)
    rw [nsmul_eq_nsmul_iff_modEq.mpr (show j % addOrderOf c ≡ j [MOD addOrderOf c] from
      Nat.mod_mod ..),hj,add_neg_cancel] at h
    exact h0 h
  have hm : Set.MapsTo (fun i : ℕ => x+i • c) (↑(range n)) (↑(A \ T)) := by
    intro i hi
    refine mem_sdiff.mpr ⟨hr i (mem_range.mp hi),fun ht => h ⟨_,ht,?_⟩⟩
    exact (AddSubgroup.zmultiples c).add_mem hx
      ((AddSubgroup.zmultiples c).nsmul_mem (AddSubgroup.mem_zmultiples c) i)
  have hcard := card_le_card_of_injOn _ hm (by
    intro i hi j hj he
    exact nsmul_injOn_Iio_addOrderOf (x := c) ((mem_range.mp hi).trans_le le)
      ((mem_range.mp hj).trans_le le) (add_left_cancel he))
  rw [card_range] at hcard
  have := card_sdiff_add_card_eq_card hsub
  omega

/-- With both reaches at most one, the shortened mass bound implies
the strict packet inequality and hence a trivial intersection. -/
theorem packet_gap {h m l : ℕ} (hh : 0 < h) (hm : 2 ≤ m) (hl : l + min h m ≤ m+1)
    {z u v R B : ℝ} (hz : z ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ R) (hv : v ≤ R)
    (hR : 0 < R) (hr : R ≤ 1) (hB : B+R ≤ l+1)
    (ht : (m:ℝ)+2 < z+u+v+B) : h = 1 ∧ 1 < z+u*v/R := by
  have hle : (l:ℝ) + ↑(min h m) ≤ m+1 := by exact_mod_cast hl
  have hg : (↑(min h m):ℝ) < z+u*v/R := by
    have h : u+v-R ≤ u*v/R := (le_div_iff₀ hR).mpr (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv)])
    linarith
  have he := trivial_intersection hh hm hz hu hu' hv hR hr hg
  rw [min_eq_left (by omega : h ≤ m),he,Nat.cast_one] at hg
  exact ⟨he,hg⟩

end UniformCount.Levels
