module

public import EvenCubes.Exceptions

/-! # Counting the cell partitions of imprimitive cycle types in §7 of the odd-order paper

The group-theoretic input is the existence of a partition with the indicated
divisibilities and sums. The counting argument below only uses those conditions.
-/

@[expose] public section

namespace EvenCubes

open Equiv Finset Filter Asymptotics

namespace CellCount

/-- The three possible groupings of four positive lengths into two or three
cells. In a cell with parameter `u` each length is divisible by `u` and their
sum is `u * b`. Singleton cells have only one possible length. -/
def Grouped (n b a c d e : ℕ) : Prop :=
  0 < a ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
    ((∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u + v = n / b ∧
      a = u * b ∧ v ∣ c ∧ v ∣ d ∧ v ∣ e ∧ c + d + e = v * b) ∨
     (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u + v = n / b ∧
      u ∣ a ∧ u ∣ c ∧ a + c = u * b ∧ v ∣ d ∧ v ∣ e ∧ d + e = v * b) ∨
     (∃ u v w : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = n / b ∧
      a = u * b ∧ c = v * b ∧ w ∣ d ∧ w ∣ e ∧ d + e = w * b))

def oneThree (n b : ℕ) (r : ℕ × ℕ × ℕ) : Fin 4 → ℕ :=
  let (u, i, j) := r
  let v := n / b - u
  ![u * b, v * i, v * j, v * (b - i - j)]

def twoTwo (n b : ℕ) (r : ℕ × ℕ × ℕ) : Fin 4 → ℕ :=
  let (u, i, j) := r
  let v := n / b - u
  ![u * i, u * (b - i), v * j, v * (b - j)]

def oneOneTwo (n b : ℕ) (r : ℕ × ℕ × ℕ) : Fin 4 → ℕ :=
  let (u, v, i) := r
  let w := n / b - u - v
  ![u * b, v * b, w * i, w * (b - i)]

/-- Use all parameters in the indicated ranges for an upper bound. Some
parameter choices may give zero parts and are harmless in this count. -/
def shapes (n b : ℕ) : Finset (Fin 4 → ℕ) :=
  let D := range (n / b)
  let B := range b
  (D ×ˢ B ×ˢ B).image (oneThree n b) ∪
  (D ×ˢ B ×ˢ B).image (twoTwo n b) ∪
  (D ×ˢ D ×ˢ B).image (oneOneTwo n b)

/-- Keep the first three parts of each reordering, as the fourth is determined
by the total for genuine compositions. -/
def reorder (s : Fin 4 → ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (univ : Finset (Perm (Fin 4))).image fun π => (s (π 0), s (π 1), s (π 2))

theorem card_reorder (s : Fin 4 → ℕ) : (reorder s).card ≤ 24 := by
  apply card_image_le.trans
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

theorem card_shapes {n b : ℕ} (hb : b ∈ n.divisors) : (shapes n b).card ≤ 3 * n^2 := by
  obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hb
  have hbn := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  have h2 : (range (n / b) ×ˢ range b ×ˢ range b).card ≤ n^2 := by
    rw [card_product, card_product, card_range, card_range, ← mul_assoc, Nat.div_mul_cancel hd,
      pow_two]
    exact Nat.mul_le_mul_left n hbn
  have h3 : (range (n / b) ×ˢ range (n / b) ×ˢ range b).card ≤ n^2 := by
    rw [card_product, card_product, card_range, card_range, Nat.div_mul_cancel hd, pow_two]
    exact Nat.mul_le_mul_right n (Nat.div_le_self n b)
  unfold shapes
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans h2) (card_image_le.trans h2)))
    (card_image_le.trans h3)).trans ?_
  omega

end CellCount

open CellCount

/-- Candidate triples for all block sizes dividing `n` and all 24 orderings. -/
def cellCandidates (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  n.divisors.biUnion fun b => (shapes n b).biUnion reorder

theorem card_cellCandidates (n : ℕ) :
    (cellCandidates n).card ≤ 72 * n^2 * n.divisors.card := by
  calc
    _ ≤ n.divisors.card * (3 * n^2 * 24) := by
      apply card_biUnion_le_card_mul
      intro b hb
      exact (card_biUnion_le_card_mul _ _ 24 (fun s _ => card_reorder s)).trans
        (Nat.mul_le_mul_right _ (card_shapes hb))
    _ = _ := by ring

theorem cellCandidates_small :
    (fun n : ℕ => ((cellCandidates n).card : ℝ)) =o[atTop] (fun n => (n : ℝ)^3) := by
  apply small_of_quadratic_divisor_bound (fun n => (cellCandidates n).card)
  exact ⟨72, Eventually.of_forall fun n => by exact_mod_cast card_cellCandidates n⟩

namespace CellCount

private theorem pair_split {b v d e : ℕ} (hv : 0 < v) (he : 0 < e)
    (hdv : v ∣ d) (hev : v ∣ e) (hs : d + e = v * b) :
    ∃ i < b, d = v * i ∧ e = v * (b - i) := by
  obtain ⟨i, rfl⟩ := hdv
  obtain ⟨j, rfl⟩ := hev
  rw [← mul_add] at hs
  have hij := Nat.mul_left_cancel hv hs
  have hj := Nat.pos_of_mul_pos_left he
  exact ⟨i, by omega, rfl, by rw [show b - i = j by omega]⟩

private theorem triple_split {b v c d e : ℕ} (hv : 0 < v) (he : 0 < e)
    (hcv : v ∣ c) (hdv : v ∣ d) (hev : v ∣ e) (hs : c + d + e = v * b) :
    ∃ i < b, ∃ j < b, c = v * i ∧ d = v * j ∧ e = v * (b - i - j) := by
  obtain ⟨i, rfl⟩ := hcv
  obtain ⟨j, rfl⟩ := hdv
  obtain ⟨k, rfl⟩ := hev
  rw [← mul_add, ← mul_add] at hs
  have hijk := Nat.mul_left_cancel hv hs
  have hk := Nat.pos_of_mul_pos_left he
  exact ⟨i, by omega, j, by omega, rfl, rfl, by rw [show b - i - j = k by omega]⟩

/-- The divisibility and sum equations reconstruct the free parameters and
the last part of each cell. -/
theorem Grouped.mem_shapes {n b a c d e : ℕ} (h : Grouped n b a c d e) :
    ![a, c, d, e] ∈ shapes n b := by
  obtain ⟨_, hc, _, he, h⟩ := h
  unfold shapes
  rcases h with h | h | h
  · obtain ⟨u, v, _, hv, huv, ha, hcv, hdv, hev, hs⟩ := h
    obtain ⟨i, hi, j, hj, hc', hd', he'⟩ := triple_split hv he hcv hdv hev hs
    refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(u, i, j), ?_, ?_⟩))
    · simp only [mem_product, mem_range]
      exact ⟨by omega, hi, hj⟩
    · simp only [oneThree, show n / b - u = v by omega, ha, hc', hd', he']
  · obtain ⟨u, v, hu, hv, huv, hau, hcu, hs, hdv, hev, ht⟩ := h
    obtain ⟨i, hi, ha', hc'⟩ := pair_split hu hc hau hcu hs
    obtain ⟨j, hj, hd', he'⟩ := pair_split hv he hdv hev ht
    refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(u, i, j), ?_, ?_⟩))
    · simp only [mem_product, mem_range]
      exact ⟨by omega, hi, hj⟩
    · simp only [twoTwo, show n / b - u = v by omega, ha', hc', hd', he']
  · obtain ⟨u, v, w, _, _, hw, huvw, ha, hc', hdw, hew, hs⟩ := h
    obtain ⟨i, hi, hd', he'⟩ := pair_split hw he hdw hew hs
    refine mem_union_right _ (mem_image.mpr ⟨(u, v, i), ?_, ?_⟩)
    · simp only [mem_product, mem_range]
      exact ⟨by omega, by omega, hi⟩
    · simp only [oneOneTwo, show n / b - u - v = w by omega, ha, hc', hd', he']

end CellCount

/-- Numerical form of the cell partition condition, allowing arbitrary
positions of the four lengths. -/
def HasCellPartition (n : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  ∃ b ∈ n.divisors, ∃ a c d e : ℕ, Grouped n b a c d e ∧
    ∃ π : Perm (Fin 4), let s := ![a, c, d, e]
                       (s (π 0), s (π 1), s (π 2)) = t

theorem HasCellPartition.mem {n : ℕ} {t : ℕ × ℕ × ℕ} (h : HasCellPartition n t) :
    t ∈ cellCandidates n := by
  obtain ⟨b, hb, a, c, d, e, hg, π, he⟩ := h
  exact mem_biUnion.mpr ⟨b, hb, mem_biUnion.mpr
    ⟨_, hg.mem_shapes, mem_image.mpr ⟨π, mem_univ _, he⟩⟩⟩

/-- Apply the count to any family for which a cell partition is known. -/
theorem card_le_of_cell_partitions {n : ℕ} {S : Finset (ℕ × ℕ × ℕ)}
    (h : ∀ t ∈ S, HasCellPartition n t) : S.card ≤ 72 * n^2 * n.divisors.card :=
  (card_le_card (show S ⊆ cellCandidates n from fun t ht => (h t ht).mem)).trans
    (card_cellCandidates n)

/-- To obtain the quantitative transitive count, it suffices to establish
the cell partition condition outside a quadratic family of further types. -/
theorem transitive_bound_of_cell_cover
    (h : ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ T : Finset (ℕ × ℕ × ℕ), T.card ≤ K * n^2 ∧
      ∀ t ∈ exceptional n \ oneOrRepeated n, HasCellPartition n t ∨ t ∈ T) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ((exceptional n \ oneOrRepeated n).card : ℝ) ≤ C * (n : ℝ)^2 * n.divisors.card := by
  obtain ⟨K, hK⟩ := h
  refine ⟨72 + K, ?_⟩
  filter_upwards [hK, eventually_ge_atTop (1 : ℕ)] with n h hpos
  obtain ⟨T, hT, hcover⟩ := h
  have hd : 0 < n.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hsub : exceptional n \ oneOrRepeated n ⊆ cellCandidates n ∪ T := by
    intro t ht
    exact mem_union.mpr ((hcover t ht).imp_left HasCellPartition.mem)
  have hle : (exceptional n \ oneOrRepeated n).card ≤ (72 + K) * n^2 * n.divisors.card := by
    rw [add_mul, add_mul]
    exact ((card_le_card hsub).trans (card_union_le _ _)).trans
      (Nat.add_le_add (card_cellCandidates n) (hT.trans (Nat.le_mul_of_pos_right _ hd)))
  exact_mod_cast hle

end EvenCubes
