module

public import EvenCubes.Projected
public import EvenCubes.StageProfile

/-! # Positive-excess links (§1)

A common endpoint t for all totals in an interval avoids moving the holes
when two links are compared. All weights use denominator t. -/

@[expose] public section
namespace EvenCubes.Counts
open Finset

variable {m g d t : ℕ} [NeZero g] {A Z : Finset ℕ} {κ : ℝ}

noncomputable def weight (t : ℕ) (B : Finset ℕ) (i : ZMod g) : ℝ :=
  g * count B i / t

omit [NeZero g] in
theorem weight_nn (B : Finset ℕ) (i : ZMod g) : 0 ≤ weight t B i := by
  unfold weight count
  positivity

theorem sum_weight (B : Finset ℕ) :
    ∑ i : ZMod g, weight t B i = (g : ℝ) * #B / t := by
  simp only [weight, ← sum_div, ← mul_sum, sum_count]

/-- Finite bounds on the length, excess and deletions. -/
structure Window (t m : ℕ) (A Z : Finset ℕ) (κ : ℝ) : Prop where
  pos : 0 < κ
  total : 0 < m
  le : m ≤ t
  near : (t : ℝ) - m ≤ κ * t
  excess : (#(holes t A) : ℝ) ≤ (1/3 - 10*κ) * t
  sub : Z ⊆ link m A
  sym : Symmetric m Z
  loss : (#(link m A \ Z) : ℝ) ≤ κ * t

noncomputable def localF (t m : ℕ) (A Z : Finset ℕ) (κ : ℝ) (i : ZMod g) :=
  max (1 - weight t (holes t A) i - weight t (holes t A) (-i) -
    weight t (link m A \ Z) i - 4*κ) 0

omit [NeZero g] in
theorem window_count (h : Window t m A Z κ) (i : ZMod g) :
    #(row (Ioo 0 m) i) ≤ #(row (holes t A) i) +
      #(row (holes t A) ((m : ZMod g)-i)) + #(row (link m A \ Z) i) + #(row Z i) := by
  have hmt := h.le
  let R := row (holes t A) ((m : ZMod g)-i)
  have sub : row (Ioo 0 m) i ⊆ row (holes t A) i ∪ R.image (m-·) ∪
      row (link m A \ Z) i ∪ row Z i := by
    intro v hv
    obtain ⟨hv,hi⟩ := mem_row.mp hv
    obtain ⟨hp,hl⟩ := mem_Ioo.mp hv
    by_cases ha : v ∈ A
    · by_cases hb : m-v ∈ A
      · by_cases hz : v ∈ Z
        · exact mem_union_right _ (mem_row.mpr ⟨hz,hi⟩)
        exact mem_union_left _ (mem_union_right _ (mem_row.mpr
          ⟨mem_sdiff.mpr ⟨mem_link.mpr ⟨⟨hp,hl⟩,ha,hb⟩,hz⟩,hi⟩))
      refine mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨m-v, mem_row.mpr ⟨mem_holes.mpr ⟨by omega,hb⟩,?_⟩,by omega⟩)))
      rw [Nat.cast_sub hl.le,hi]
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_row.mpr ⟨mem_holes.mpr ⟨by omega,ha⟩,hi⟩)))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _)) _))

variable (h : Window t m A Z κ)
include h

theorem Window.mean : (1/3 + 8*κ) * (g : ℝ) < ∑ i : ZMod g, localF t m A Z κ i := by
  have ht := h.total.trans_le h.le
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hg : (0:ℝ) < g := Nat.cast_pos.mpr (NeZero.pos _)
  have neg : (∑ i : ZMod g, weight t (holes t A) (-i)) =
      ∑ i : ZMod g, weight t (holes t A) i := Equiv.sum_comp (Equiv.neg _) _
  unfold localF
  refine lt_of_lt_of_le ?_ (sum_le_sum fun _ _ => le_max_left _ _)
  simp only [sum_sub_distrib,neg,sum_weight,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  field_simp
  linarith [h.excess,h.loss,mul_pos h.pos ht']

omit [NeZero g] in
theorem Window.one (i : ZMod g) : localF t m A Z κ i ≤ 1 := by
  refine max_le ?_ zero_le_one
  linarith [weight_nn (t:=t) (holes t A) i,weight_nn (t:=t) (holes t A) (-i),
    weight_nn (t:=t) (link m A \ Z) i,h.pos]

theorem Window.overlap (hd : g ∣ m) (hb : (3:ℝ)*g ≤ κ*t) (i : ZMod g)
    (hi : 0 < localF t m A Z κ i) :
    (localF t m A Z κ i + κ) * t ≤ g * count Z i := by
  have a := window_count h i
  rw [(ZMod.natCast_eq_zero_iff ..).mpr hd,zero_sub] at a
  have b := (row_interval i 0 m).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right a 3)) 0)
  have c := Nat.cast_le (α:=ℝ) |>.mpr b
  push_cast at c
  unfold localF at hi ⊢
  rw [max_eq_left (lt_max_iff.mp hi |>.resolve_right (lt_irrefl _)).le]
  have ht := h.total.trans_le h.le
  unfold weight count
  simp only [add_mul,sub_mul,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr ht.ne' : (t:ℝ) ≠ 0)]
  linarith only [c,h.near,hb]

theorem Window.profile (π : ZMod g →+* ZMod d)
    (hd : g ∣ m) (hb : (3:ℝ)*g ≤ κ*t) (ht : testedPairs m d Z = ∅)
    (hk : ∀ q : ℕ, q ∣ m/g → κ*q ≤ 1 → q ≤ 1) :
    Projected π (Z.image (Nat.cast : ℕ → ZMod g)) (localF t m A Z κ) := by
  have hm := Nat.mul_div_cancel' hd
  have : NeZero (m/g) := ⟨(Nat.pos_of_mul_pos_left (h.total.trans_eq hm.symm)).ne'⟩
  refine project_rows hm.symm h.sym ht h.pos hk (fun _ => le_max_right ..) h.one ?_ ?_
  · have hs : Symmetric m (link m A \ Z) := by
      intro v hv
      obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
      obtain ⟨hp,hl,hr⟩ := link_symmetric _ _ v hv
      refine ⟨hp,hl,mem_sdiff.mpr ⟨hr,fun hh => hn ?_⟩⟩
      simpa [Nat.sub_sub_self hl.le] using (h.sym _ hh).2.2
    intro i
    simp only [localF,neg_neg,weight,count,row_neg hs hd]
    congr 1
    ring
  · intro i hi
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos g) : (0:ℝ) < g)
    rw [mul_left_comm,← Nat.cast_mul,hm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) (add_pos hi h.pos).le).trans
      (h.overlap hd hb i hi)

end EvenCubes.Counts
