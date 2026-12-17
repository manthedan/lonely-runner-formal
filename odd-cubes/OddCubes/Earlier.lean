module

public import OddCubes.Profile

/-! # Earlier markings and the current profile

The two residue coordinates in Section 5 correspond to the coprime moduli g
and d. Translation by the earlier representative acts only on the first
coordinate. The weights below are normalized by the current link length.
-/

@[expose] public section

namespace OddCubes

open Finset

/-- Count one hole on each covered pair and another on pairs with both
entries missing. The sets of pairs are indexed by their first entries. -/
theorem hole_pair_count {α : Type*} [DecidableEq α] {T L R E : Finset α}
    (hcover : T ⊆ (L ∪ R) ∪ E) : #T + #(L ∩ R) ≤ #L + #R + #E := by
  have h := (card_le_card hcover).trans (card_union_le _ _)
  have := card_union_add_card_inter L R
  omega

/-- Two marginal counts on the short prefix force double holes there. -/
theorem double_hole_count {α : Type*} [DecidableEq α] {P L R : Finset α} :
    #(P ∩ L) + #(P ∩ R) ≤ #P + #(L ∩ R) := by
  have h₁ := card_le_card (show P ∩ L ∪ P ∩ R ⊆ P from
    union_subset inter_subset_left inter_subset_left)
  have h₂ := card_le_card (show P ∩ L ∩ (P ∩ R) ⊆ L ∩ R from
    inter_subset_inter inter_subset_right inter_subset_right)
  have := card_union_add_card_inter (P ∩ L) (P ∩ R)
  omega

/-- The baseline terms from the length-y tails and the double occurrences
on the length-(x−y) prefix cancel after subtracting the two current baselines.
Here k is the number of refined classes and D is the double-hole count. -/
theorem earlier_pair_bound {n x y k a b H J C D : ℝ} (hk : 0 < k) (hm : x < n)
    (hdouble : (x - y) * (a + b - 1) / k ≤ D)
    (hcover : (n - y + y * (a + b)) / k + D ≤ H + J + C) :
    1 ≤ (k * H - x * a) / (n - x) + (k * J - x * b) / (n - x) +
      k * C / (n - x) := by
  have ht : (n - y + y * (a + b) + (x - y) * (a + b - 1)) / k ≤ H + J + C := by
    rw [add_div]
    exact (add_le_add_right hdouble _).trans hcover
  rw [div_le_iff₀ hk] at ht
  rw [← add_div, ← add_div, le_div_iff₀ (sub_pos.mpr hm)]
  linarith only [ht]

variable {g d : ℕ}

/-- Mean over the lifts of a single current row. -/
noncomputable def liftAverage [NeZero d] (F : ZMod g × ZMod d → ℝ) (i : ZMod g) : ℝ :=
  (∑ j, F (i, j)) / d

/-- The assumption on missing lifts is the normalized pair inequality
after double-hole counting. -/
structure EarlierWeights (S : Finset (ZMod d)) (y : ZMod g)
    (H C : ZMod g × ZMod d → ℝ) : Prop where
  small : 2 * #S ≤ d
  holes : ∀ r, 0 ≤ H r
  deletions : ∀ r, 0 ≤ C r
  missing : ∀ i, ∀ j ∉ S, 1 ≤ H (i, j) + H (i + y, j) + C (i, j)

variable [NeZero d] {S : Finset (ZMod d)} {y : ZMod g} {H C : ZMod g × ZMod d → ℝ}
    {f h : ZMod g → ℝ} {κ : ℝ}

/-- At least half of the lifts are missing. Each contributes one to
the sum of the two hole weights and the deletion weight. -/
theorem EarlierWeights.row_bound (w : EarlierWeights S y H C) (i : ZMod g) :
    1 / 2 - liftAverage C i ≤ liftAverage H i + liftAverage H (i + y) := by
  have hc : d ≤ 2 * #(Sᶜ) := by
    rw [card_compl, ZMod.card]
    have := w.small
    omega
  have ht : (d : ℝ) / 2 ≤ ∑ j, (H (i, j) + H (i + y, j) + C (i, j)) := by
    calc
      _ ≤ (#(Sᶜ) : ℝ) := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        (by rw [mul_comm]; exact_mod_cast hc)
      _ = ∑ _j ∈ Sᶜ, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ Sᶜ, (H (i, j) + H (i + y, j) + C (i, j)) :=
        sum_le_sum fun j hj => w.missing i j (mem_compl.mp hj)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
        add_nonneg (add_nonneg (w.holes _) (w.holes _)) (w.deletions _)
  rw [sum_add_distrib, sum_add_distrib] at ht
  unfold liftAverage
  rw [sub_le_iff_le_add, ← add_div, ← add_div, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos d))]
  linarith

/-- When a profile value is zero the excess is zero. Otherwise add the
two linear bounds on the positive portions of the profile. -/
theorem EarlierWeights.defect_bound (w : EarlierWeights S y H C)
    (hav : ∀ i, h i = liftAverage H i) (hf : ∀ i, f i ≤ max (1 - 2 * h i) 0)
    (i : ZMod g) : defect f y i ≤ 2 * liftAverage C i := by
  have hn (j : ZMod g) : 0 ≤ h j := by
    rw [hav]
    exact div_nonneg (sum_nonneg fun _ _ => w.holes _) (Nat.cast_nonneg _)
  have hc : 0 ≤ liftAverage C i :=
    div_nonneg (sum_nonneg fun _ _ => w.deletions _) (Nat.cast_nonneg _)
  have hrow := w.row_bound i
  rw [← hav, ← hav] at hrow
  refine max_le ?_ (by positivity)
  have hi := hf i
  have hj := hf (i + y)
  rcases le_max_iff.mp hi with hi|hi <;> rcases le_max_iff.mp hj with hj|hj <;>
    linarith [hn i, hn (i + y)]

/-- Lemma 4 after passage to the normalized refined counts. A mean
deletion weight of at most 2κ suffices for membership in D at tolerance 4κ. -/
theorem EarlierWeights.mem_shifts [NeZero g] (w : EarlierWeights S y H C) (hy : IsUnit y)
    (hav : ∀ i, h i = liftAverage H i) (hf : ∀ i, f i ≤ max (1 - 2 * h i) 0)
    (hC : ∑ i, liftAverage C i ≤ 2 * κ * g) : y ∈ shifts f (4 * κ) := by
  refine OddCubes.mem_shifts.mpr ⟨hy, ?_⟩
  have ht := sum_le_sum (s := univ) fun i _ => w.defect_bound hav hf i
  rw [← mul_sum] at ht
  linarith

/-- The total deletion bound κ n, before normalization, gives mean deletion
weight at most 2κ because the current link has length at least n / 2. -/
theorem lift_deletion_bound [NeZero g] {n x : ℝ} (hm : x < n) (hx : 2 * x ≤ n)
    (hκ : 0 ≤ κ) (hc : ∑ i, ∑ j, C (i, j) ≤ κ * n) :
    ∑ i, liftAverage (fun r => (g : ℝ) * d * C r / (n - x)) i ≤ 2 * κ * g := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos _)
  have hg : (0 : ℝ) < g := Nat.cast_pos.mpr (NeZero.pos _)
  have ht : ∑ i, ∑ j, C (i, j) ≤ 2 * κ * (n - x) := by
    linarith [mul_le_mul_of_nonneg_left hx hκ]
  simp only [liftAverage, ← sum_div, ← mul_sum]
  rw [div_le_iff₀ hd, div_le_iff₀ (sub_pos.mpr hm)]
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hg.le hd.le)]

/-- Combine the two marginal count estimates of Section 5 with the exact
profile formula. H and C are measured before normalizing by the link length,
and a gives the conditional proportions in the refined classes. -/
theorem earlier_mem_shifts [NeZero g] {n x z : ℝ} (hy : IsUnit y)
    (hm : x < n) (hx : 2 * x ≤ n) (hκ : 0 ≤ κ) (hS : 2 * #S ≤ d)
    (a D : ZMod g × ZMod d → ℝ)
    (hbase : ∀ r, x * a r ≤ (g : ℝ) * d * H r)
    (hdel : ∀ r, 0 ≤ C r) (hc : ∑ i, ∑ j, C (i, j) ≤ κ * n)
    (hdouble : ∀ i, ∀ j ∉ S, (x - z) * (a (i, j) + a (i + y, j) - 1) /
      ((g : ℝ) * d) ≤ D (i, j))
    (hcover : ∀ i, ∀ j ∉ S, (n - z + z * (a (i, j) + a (i + y, j))) /
      ((g : ℝ) * d) + D (i, j) ≤ H (i, j) + H (i + y, j) + C (i, j))
    (hav : ∀ i, h i = liftAverage (fun r => ((g : ℝ) * d * H r - x * a r) / (n - x)) i)
    (e : ZMod g → ℝ) (he : ∀ i, 0 ≤ e i)
    (hf : ∀ i, f i = max (1 - 2 * h i - 2 * e i - κ) 0) :
    y ∈ shifts f (4 * κ) := by
  have hk : 0 < (g : ℝ) * d :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos _)) (Nat.cast_pos.mpr (NeZero.pos _))
  have w : EarlierWeights S y
      (fun r => ((g : ℝ) * d * H r - x * a r) / (n - x))
      (fun r => (g : ℝ) * d * C r / (n - x)) := by
    refine ⟨hS, fun r => div_nonneg (sub_nonneg.mpr (hbase r)) (sub_nonneg.mpr hm.le),
      fun r => div_nonneg (mul_nonneg hk.le (hdel r)) (sub_nonneg.mpr hm.le), ?_⟩
    exact fun i j hj => earlier_pair_bound hk hm (hdouble i j hj) (hcover i j hj)
  apply w.mem_shifts hy hav _ (lift_deletion_bound hm hx hκ hc)
  intro i
  rw [hf]
  exact max_le_max (by linarith [he i]) le_rfl

end OddCubes
