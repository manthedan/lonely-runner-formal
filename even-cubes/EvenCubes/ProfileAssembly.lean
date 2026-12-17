module

public import EvenCubes.RowKneser
public import EvenCubes.Matching
public import EvenCubes.Profile

/-!
# Assembly of the finite row profile (odd-order §4)

The inputs are the row overlap bounds and the hole and deletion weights
on each relevant cyclic refinement. The bound on the number of occupied
lifts follows from Kneser before applying the matching estimate.
-/

@[expose] public section

namespace EvenCubes

open Finset Kneser
open scoped Pointwise

section Triple

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A B C : Finset G} {x y z κ : ℝ}

/-- The data for equation (4) in cyclic coordinates. Each occupied lift
corresponds to one period coset. The last inequality sums the weights
within each row separately, before applying any matching. -/
def RefinedRows (A B C : Finset G) (x y z κ : ℝ) : Prop :=
  0 < x → 0 < y → 0 < z →
  (1 + κ) * Fintype.card G < (#A : ℝ) + #B + #C →
  let P := period (A + B)
  ∀ (q : ℕ) [NeZero q], κ * q ≤ 1 → Fintype.card G = q * #P →
    ∃ (S : Fin 3 → Finset (ZMod q)) (H E : Fin 3 → ZMod q → ℝ),
      #(A + P) = #(S 0) * #P ∧ #(B + P) = #(S 1) * #P ∧ #(C + P) = #(S 2) * #P ∧
      (∀ i, LiftWeights (S i) (H i) (E i)) ∧
      ∀ i, (q : ℝ) * ![x, y, z] i ≤ q - 2 * ((∑ r, H i r) + ∑ r, E i r)

/-- Equation (1) for a single triple of nonempty rows after absorbing the
carry into the output row. -/
theorem profile_triple_bound (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (hd : Disjoint (A + B) C) (hκ : 0 < κ)
    (hx : 0 < x → (x + κ) * Fintype.card G ≤ #A)
    (hy : 0 < y → (y + κ) * Fintype.card G ≤ #B)
    (hz : 0 < z → (z + κ) * Fintype.card G ≤ #C)
    (hw : RefinedRows A B C x y z κ) : x + y + z ≤ 1 := by
  by_cases h : x ≤ 0 ∨ y ≤ 0 ∨ z ≤ 0 ∨
      (#A : ℝ) + #B + #C ≤ (1 + κ) * Fintype.card G
  · exact row_profile_small ha hb hc hd hκ.le hx hy hz h
  push Not at h
  obtain ⟨h₁, h₂, h₃, hbig⟩ := h
  obtain ⟨q, a, b, c, hq, _, _, _, hk, hg, ea, eb, ec, hs⟩ :=
    row_kneser ha hb hc hd hκ hbig
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨S, H, E, ea', eb', ec', hW, hf⟩ := hw h₁ h₂ h₃ hbig q hk hg
  have hp : 0 < #(period (A + B)) := card_pos.mpr ⟨0, zero_period _⟩
  have hsize : ∑ i, #(S i) ≤ q + 1 := by
    rw [Fin.sum_univ_three, Nat.eq_of_mul_eq_mul_right hp (ea'.symm.trans ea),
      Nat.eq_of_mul_eq_mul_right hp (eb'.symm.trans eb),
      Nat.eq_of_mul_eq_mul_right hp (ec'.symm.trans ec)]
    exact hs
  have hsum := three_row_profile_bound hW hsize ![x, y, z] hf
  rw [Fin.sum_univ_three] at hsum
  exact hsum

end Triple

variable {g : ℕ} {κ ε : ℝ} {h e : ZMod g → ℝ}

/-- The nonnegative part of the overlap bound after paying for deletions
and a fixed slack. -/
noncomputable def linkProfile (h e : ZMod g → ℝ) (κ : ℝ) (i : ZMod g) : ℝ :=
  max (1 - 2 * h i - 2 * e i - κ) 0

theorem linkProfile_le (he : ∀ i, 0 ≤ e i) (hκ : 0 ≤ κ) (i : ZMod g) :
    linkProfile h e κ i ≤ max (1 - 2 * h i) 0 :=
  max_le_max (by linarith [he i]) le_rfl

/-- The final inequality in `RefinedRows` follows by averaging the
refined hole and deletion counts back to each coarse row. -/
theorem linkProfile_lift_bound {q : ℕ} [NeZero q] {i : ZMod g}
    {H E : ZMod q → ℝ} (hκ : 0 ≤ κ) (hi : 0 < linkProfile h e κ i)
    (hh : ∑ r, H r = (q : ℝ) * h i) (he : ∑ r, E r = (q : ℝ) * e i) :
    (q : ℝ) * linkProfile h e κ i ≤ q - 2 * ((∑ r, H r) + ∑ r, E r) := by
  unfold linkProfile at hi ⊢
  rw [lt_max_iff] at hi
  rw [max_eq_left (hi.resolve_right (lt_irrefl _)).le, hh, he]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hκ]

section Rows

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {R : ZMod g → Finset G} {S : Finset (ZMod g)}

omit [AddCommGroup G] [DecidableEq G] in
theorem profile_overlap (he : ∀ i, 0 ≤ e i)
    (ho : ∀ i, (1 - 2 * h i - e i) * Fintype.card G ≤ #(R i))
    (i : ZMod g) (hi : 0 < linkProfile h e κ i) :
    (linkProfile h e κ i + κ) * Fintype.card G ≤ #(R i) := by
  unfold linkProfile at hi ⊢
  rw [lt_max_iff] at hi
  rw [max_eq_left (hi.resolve_right (lt_irrefl _)).le]
  exact (mul_le_mul_of_nonneg_right (by linarith [he i]) (Nat.cast_nonneg _)).trans (ho i)

omit [DecidableEq G] in
theorem profile_supported (he : ∀ i, 0 ≤ e i) (hκ : 0 ≤ κ)
    (ho : ∀ i, (1 - 2 * h i - e i) * Fintype.card G ≤ #(R i))
    (i : ZMod g) (hi : 0 < linkProfile h e κ i) : (R i).Nonempty := by
  have hp : (0 : ℝ) < Fintype.card G := by positivity
  have ht := mul_pos (add_pos_of_pos_of_nonneg hi hκ) hp
  exact card_pos.mp (Nat.cast_pos.mp (ht.trans_le (profile_overlap he ho i hi)))

/-- Lemma 3 from the finite overlap and lift estimates. `S` counts all
occupied rows, even those whose profile value vanishes. -/
theorem assemble_profile
    (hs : ∀ i, i ∈ S ↔ (R i).Nonempty)
    (hh : ∀ i, 0 ≤ h i) (he : ∀ i, 0 ≤ e i) (hκ : 0 < κ)
    (hhs : ∀ i, h (-i) = h i) (hes : ∀ i, e (-i) = e i)
    (ho : ∀ i, (1 - 2 * h i - e i) * Fintype.card G ≤ #(R i))
    (hr : ∀ i ∈ S, ∀ j ∈ S, i + j ∈ S → IsCoprime i j →
      ∃ c : G, Disjoint (R i + R j) (R (i + j) + {c}) ∧
        RefinedRows (R i) (R j) (R (i + j) + {c})
          (linkProfile h e κ i) (linkProfile h e κ j) (linkProfile h e κ (i + j)) κ) :
    Profile S (linkProfile h e κ) := by
  refine ⟨fun _ ↦ le_max_right _ _, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (linkProfile_le he hκ.le i).trans (max_le (by linarith [hh i]) zero_le_one)
  · intro i
    simp only [linkProfile, hhs, hes]
  · intro i hi
    exact (hs i).mpr (profile_supported he hκ.le ho i hi)
  · intro i hi j hj hk hcop
    obtain ⟨c, hd, hw⟩ := hr i hi j hj hk hcop
    refine profile_triple_bound ((hs i).mp hi) ((hs j).mp hj)
      (add_nonempty.mpr ⟨(hs _).mp hk, singleton_nonempty c⟩) hd hκ
      (profile_overlap he ho i) (profile_overlap he ho j) ?_ hw
    rw [card_add_singleton]
    exact profile_overlap he ho _

end Rows

variable [NeZero g]

/-- Taking the positive part can only increase the mean in (3). -/
theorem linkProfile_sum (hh : ∑ i, h i ≤ (1 / 3 - ε) * g)
    (he : ∑ i, e i ≤ 2 * κ * g) :
    (1 / 3 + 2 * ε - 5 * κ) * g ≤ ∑ i, linkProfile h e κ i := by
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ ↦
    le_max_left (1 - 2 * h i - 2 * e i - κ) (0 : ℝ))
  simp only [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_sum]
  linarith

/-- The strict mean threshold for Lemma 1 at the chosen slack. -/
theorem linkProfile_mean (hε : 0 < ε) (hκ : κ = ε / 100)
    (hh : ∑ i, h i ≤ (1 / 3 - ε) * g)
    (he : ∑ i, e i ≤ 2 * κ * g) :
    (1 / 3 + 4 * κ) * g < ∑ i, linkProfile h e κ i := by
  refine lt_of_lt_of_le ?_ (linkProfile_sum hh he)
  exact mul_lt_mul_of_pos_right (by linarith) (Nat.cast_pos.mpr (NeZero.pos g))

/-- The two mean inputs in (3), obtained directly from the global hole
count, the unmarked density and the deletion budget. Real counts also
allow normalized limiting data. -/
theorem profile_weight_sums {n x : ℝ} (hx : 0 ≤ x) (hhalf : 2 * x ≤ n) (hm : x < n)
    (hε : 0 ≤ ε) (hκ : 0 ≤ κ) {H C a : ZMod g → ℝ}
    (hH : ∑ i, H i ≤ (1 / 3 - ε) * n)
    (ha : (g : ℝ) / 3 ≤ ∑ i, a i)
    (hC : ∑ i, C i ≤ κ * n) :
    (∑ i, ((g : ℝ) * H i - x * a i) / (n - x)) ≤ (1 / 3 - ε) * g ∧
    (∑ i, (g : ℝ) * C i / (n - x)) ≤ 2 * κ * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  simp only [← sum_div, sum_sub_distrib, ← mul_sum, div_le_iff₀ (sub_pos.mpr hm)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hH hg, mul_le_mul_of_nonneg_left ha hx,
      mul_nonneg (mul_nonneg hx hε) hg]
  · linarith only [mul_le_mul_of_nonneg_left hC hg,
      mul_le_mul_of_nonneg_left hhalf (mul_nonneg hg hκ)]

end EvenCubes
