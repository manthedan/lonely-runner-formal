module

public import EvenCubes.Total
public import EvenCubes.Independent

/-! # Comparing two totals in a common window (§2) -/

@[expose] public section
namespace EvenCubes.Counts
open Finset Marking
open scoped Pointwise

variable {m g d t : ℕ} [NeZero g] [NeZero d] {A Z : Finset ℕ} {κ : ℝ}

theorem sparse_row (hs : Symmetric m Z) (hc : d.Coprime g)
    (h : 2 * #(Z.image (Nat.cast : ℕ → ZMod d)) ≤ d) (i : ZMod g) :
    2 * g * #(row Z i) ≤ m + d*g := by
  let S := Z.image (Nat.cast : ℕ → ZMod d)
  have sub : row Z i ⊆ refinedPrefix S i m := by
    intro v hv
    obtain ⟨hv,hi⟩ := mem_row.mp hv
    exact mem_filter.mpr ⟨mem_range.mpr (hs _ hv).2.1,mem_image_of_mem _ hv,hi⟩
  have hle := (refinedPrefix_bounds hc S i m).2
  rw [hc.lcm_eq_mul] at hle
  have hc' : 2 * #(compatibleRows S 1 i) ≤ d :=
    (Nat.mul_le_mul_left _ (card_filter_le ..)).trans h
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos d)
  calc
    _ = 2 * (d*g * #(row Z i)) := by ring
    _ ≤ 2 * ((m+d*g) * #(compatibleRows S 1 i)) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (card_le_card sub)).trans hle)
    _ = (m+d*g) * (2 * #(compatibleRows S 1 i)) := by ring
    _ ≤ _ := by rw [mul_comm d (m+d*g)]; exact Nat.mul_le_mul_left _ hc'

theorem Window.compare (h : Window t m A Z κ) (hc : d.Coprime g)
    (hs : 2 * #(Z.image (Nat.cast : ℕ → ZMod d)) ≤ d)
    (hb : ((d:ℝ)+6)*g ≤ κ*t) (i : ZMod g) :
    1/2 - 2*κ ≤ weight t (holes t A) i + weight t (holes t A) ((m:ZMod g)-i) +
      weight t (link m A \ Z) i := by
  have a := window_count h i
  have b := (row_interval i 0 m).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right a 3)) 0)
  have c := Nat.cast_le (α:=ℝ) |>.mpr b
  have e := Nat.cast_le (α:=ℝ) |>.mpr (sparse_row h.sym hc hs i)
  push_cast at c e
  have ht : (0:ℝ) < t := Nat.cast_pos.mpr (h.total.trans_le h.le)
  unfold weight count
  rw [← add_div,← add_div,le_div_iff₀ ht]
  linarith only [c,e,hb,h.near,mul_pos h.pos ht]

def Witness (t g : ℕ) (A : Finset ℕ) (κ : ℝ) (r : ZMod g) : Prop :=
  ∃ (m d : ℕ) (_ : NeZero d) (Z : Finset ℕ), Window t m A Z κ ∧ (m : ZMod g) = r ∧
    d.Coprime g ∧ 2 * #(Z.image (Nat.cast : ℕ → ZMod d)) ≤ d ∧ ((d:ℝ)+6)*g ≤ κ*t

omit [NeZero d] in
theorem Witness.estimate {r : ZMod g} (h : Witness t g A κ r) :
    ∃ e : ZMod g → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i, e i ≤ κ*g) ∧
      ∀ i, 1/2 - 2*κ ≤ weight t (holes t A) i + weight t (holes t A) (r-i) + e i := by
  obtain ⟨m,d,hd,Z,h,rfl,hc,hs,hb⟩ := h
  refine ⟨weight t (link m A \ Z),weight_nn _,?_,h.compare hc hs hb⟩
  rw [sum_weight,div_le_iff₀ (Nat.cast_pos.mpr (h.total.trans_le h.le))]
  linarith only [mul_le_mul_of_nonneg_left h.loss (Nat.cast_nonneg (α:=ℝ) g)]

omit [NeZero d] in
theorem Window.shift (h : Window t m A Z κ) {r : ZMod g} (hr : IsUnit r)
    (hp : Witness t g A κ r) (hn : Witness t g A κ (-r)) :
    r ∈ shifts (localF t m A Z κ) (8*κ) := by
  obtain ⟨e,he,se,pe⟩ := hp.estimate
  obtain ⟨b,hb,sb,pb⟩ := hn.estimate
  refine mem_shifts.mpr ⟨hr,?_⟩
  have aux (i : ZMod g) :
      defect (localF t m A Z κ) r i ≤ e (-i) + b i := by
    have h0 := add_nonneg (he (-i)) (hb i)
    refine max_le ?_ h0
    by_cases hi : 0 < localF t m A Z κ i
    · by_cases hj : 0 < localF t m A Z κ (i+r)
      · have a := pe (-i)
        have c := pb i
        rw [sub_neg_eq_add,add_comm r i] at a
        rw [show -r-i = -(i+r) by abel] at c
        unfold localF at hi hj ⊢
        rw [max_eq_left ((lt_max_iff.mp hi).resolve_right (lt_irrefl _)).le,
          max_eq_left ((lt_max_iff.mp hj).resolve_right (lt_irrefl _)).le]
        linarith only [a,c,h.pos,weight_nn (t:=t) (link m A \ Z) i,
          weight_nn (t:=t) (link m A \ Z) (i+r)]
      · linarith [h.one i]
    · linarith [h.one (i+r)]
  refine (sum_le_sum (s := univ) (fun i _ => aux i)).trans ?_
  rw [sum_add_distrib,show (∑ i, e (-i)) = ∑ i, e i from Equiv.sum_comp (Equiv.neg _) e]
  linarith [mul_nonneg h.pos.le (Nat.cast_nonneg (α:=ℝ) g)]

omit [NeZero d] in
theorem projection_size {V D : Finset (ZMod g)} (hv : ∀ i ∈ V, IsUnit i)
    (hD : 11 * #D ≤ 4 * g) (hi : ∀ i ∈ V, -i ∈ V → i ∈ D) :
    22 * #V + 11 * #(nonunitRows g) ≤ 15 * g := by
  have hu : V ∪ -V ⊆ (nonunitRows g)ᶜ := by
    intro i h
    simp only [mem_compl,mem_nonunitRows,not_not]
    rcases mem_union.mp h with h|h
    · exact hv i h
    · obtain ⟨j,hj,rfl⟩ := mem_neg.mp h
      exact (hv j hj).neg
  have he : V ∩ -V ⊆ D := fun i h => hi i (mem_inter.mp h).1 (by obtain ⟨y,hy,rfl⟩ := mem_neg.mp (mem_inter.mp h).2; simpa using hy)
  have a := card_le_card hu
  rw [card_compl,ZMod.card] at a
  have b := card_union_add_card_inter V (-V)
  rw [card_neg] at b
  have c := card_le_univ (nonunitRows g)
  rw [ZMod.card] at c
  have := card_le_card he
  omega

end EvenCubes.Counts
