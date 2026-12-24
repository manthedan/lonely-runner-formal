module

public import Paper2UniformShift.GatherFive
public import Paper2UniformShift.Baseline
public import Paper2UniformShift.Independent
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! # Non-collinear sets of four, five and six vectors

Fix two different vectors `a`, `b` of a non-collinear set and an integer linear form `x` that takes
the same value at `a` and `b` and is not constant on the set. A second form `y` separates all
vectors. The vectors with one value of `x` form a class. The time belonging to `y` gathers the
classes with several members, the time belonging to `x` moves the classes against each other, and the
results for at most five integer speeds apply to both. If `a` and `b` are the extreme vectors for
`y`, every other pair in one class has a smaller difference of `y`, which excludes the only
exceptional configuration (two pairs with equal differences). -/

@[expose] public section
noncomputable section

namespace Paper2

section
variable {ι : Type*} {x y : ι → ℤ}

/-- The runners in the list `l`, with speeds `(x i, y i)`, are within `ρ` of one point at some
two-dimensional time. -/
def On (x y : ι → ℤ) (α : ι → Circ) (ρ : ℝ) (l : List ι) : Prop :=
  ∃ s t c : Circ, ∀ i ∈ l, ‖α i + x i • s + y i • t - c‖ ≤ ρ

/-- The two-dimensional version of `Gathers`. -/
def Gathers₂ (x y : ι → ℤ) (ρ : ℝ) : Prop :=
  ∀ α : ι → Circ, ∃ s t c : Circ, ∀ i, ‖α i + x i • s + y i • t - c‖ ≤ ρ

theorem norm_ride {a s p z : Circ} {X X' : ℤ} (h : X = X') :
    ‖a + X • s + p - (z + X' • s)‖ = ‖a + p - z‖ := by
  subst h; congr 1; abel

/-- `i, j` is a pair with equal `x`, and every other pair is closer with respect to `y`. -/
def Longest (x y : ι → ℤ) : Prop := ∃ i j, i ≠ j ∧ x i = x j ∧
  ∀ k l, |y i - y j| ≤ |y k - y l| → (k = i ∧ l = j) ∨ (k = j ∧ l = i)

theorem Longest.ne [LinearOrder ι] (h : Longest x y) {i j k l : ι}
    (hu : (∀ a b, a < b → x a = x b → (a = i ∧ b = j) ∨ (a = k ∧ b = l)) ∧ (i, j) ≠ (k, l) ∧
      i < j ∧ k < l) : |y i - y j| ≠ |y k - y l| := by
  obtain ⟨a, b, hab, hx, hL⟩ := h
  obtain ⟨hu, hne, hij, hkl⟩ := hu
  intro he
  have h1 : ∀ a b, a < b → x a = x b → (∀ k l, |y a - y b| ≤ |y k - y l| →
      (k = a ∧ l = b) ∨ (k = b ∧ l = a)) → False := by
    intro a b hab hx hL
    rcases hu a b hab hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hL k l he.le with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact absurd hij (not_lt.2 hkl.le)
    · rcases hL i j he.ge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact absurd hij (not_lt.2 hkl.le)
  rcases lt_or_gt_of_ne hab with h2 | h2
  · exact h1 a b h2 hx hL
  · exact h1 b a h2 hx.symm fun k l hkl => (hL k l (by rwa [abs_sub_comm])).symm

/-- Of two pairs with different gaps, one meets while the other is within `1 / 4`. -/
theorem exists_pairs (hy : Function.Injective y) (α : ι → Circ) {i j k l : ι} (hij : i ≠ j)
    (hkl : k ≠ l) (hne : |y i - y j| ≠ |y k - y l|) : ∃ t z w : Circ, ∃ ρ₁ ρ₂ : ℝ, 0 ≤ ρ₁ ∧ 0 ≤ ρ₂ ∧
      ρ₁ ≤ 1 / 8 ∧ ρ₂ ≤ 1 / 8 ∧
      (‖α i + y i • t - z‖ ≤ ρ₁ ∧ ‖α j + y j • t - z‖ ≤ ρ₁) ∧
      ‖α k + y k • t - w‖ ≤ ρ₂ ∧ ‖α l + y l • t - w‖ ≤ ρ₂ := by
  have key : ∀ {i j k l : ι}, i ≠ j → k ≠ l → |y k - y l| < |y i - y j| → ∃ t z w : Circ,
      (‖α i + y i • t - z‖ ≤ 0 ∧ ‖α j + y j • t - z‖ ≤ 0) ∧
      ‖α k + y k • t - w‖ ≤ 1 / 8 ∧ ‖α l + y l • t - w‖ ≤ 1 / 8 := by
    intro i j k l hij hkl hlt
    obtain ⟨t, h1, h2⟩ := exists_meet_quarter α (hy.ne hij) (k := k) (l := l) fun h =>
      sub_ne_zero.2 (hy.ne hkl) (Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).2 h) hlt)
    obtain ⟨w, h3, h4⟩ := exists_mid (α k + y k • t) (α l + y l • t)
    exact ⟨t, _, w, ⟨by rw [sub_self, norm_zero], by rw [h1, sub_self, norm_zero]⟩,
      by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨t, z, w, h1, h2⟩ := key hkl hij h
    exact ⟨t, w, z, 1 / 8, 0, by norm_num, le_rfl, le_rfl, by norm_num, h2, h1⟩
  · obtain ⟨t, z, w, h1, h2⟩ := key hij hkl h
    exact ⟨t, z, w, 0, 1 / 8, le_rfl, by norm_num, by norm_num, le_rfl, h1, h2⟩

/-- Split a statement about all members of an explicit list. -/
macro "unlist" : tactic => `(tactic|
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true])

/-- A point within `ρ₁` of a centre that itself is within `δ` of `c`. -/
theorem exists_wide {c z : Circ} {δ ρ₁ R : ℝ} (h : ‖z - c‖ ≤ δ) (h1 : ρ₁ ≤ R) (h2 : δ ≤ R)
    (h3 : ρ₁ + 2 * δ ≤ 2 * R) : ∃ c' : Circ,
    (∀ p, ‖p - z‖ ≤ ρ₁ → ‖p - c'‖ ≤ R) ∧ ∀ p, ‖p - c‖ ≤ δ → ‖p - c'‖ ≤ R :=
  exists_common z c h1 h2 (by linarith)

variable (hy : Function.Injective y) (α : ι → Circ)
include hy

/-! ### Two classes -/

omit hy in
theorem two_classes {R : ℝ} {l m : List ι} {X Y : ℤ} (hXY : X ≠ Y) (hl : ∀ i ∈ l, x i = X)
    (hm : ∀ i ∈ m, x i = Y) (h : ∃ t z w : Circ, (∀ i ∈ l, ‖α i + y i • t - z‖ ≤ R) ∧
      ∀ i ∈ m, ‖α i + y i • t - w‖ ≤ R) : On x y α R (l ++ m) := by
  obtain ⟨t, z, w, h1, h2⟩ := h
  obtain ⟨s, hs⟩ := exists_meet hXY z w
  refine ⟨s, t, z + X • s, fun i hi => ?_⟩
  rcases List.mem_append.1 hi with hi | hi
  · rw [norm_ride (hl i hi)]; exact h1 i hi
  · rw [hs, norm_ride (hm i hi)]; exact h2 i hi

theorem shape_3_1 {i j k l : ι} (hn : [i, j, k].Nodup)
    (h : x i = x j ∧ x i = x k ∧ x i ≠ x l) : On x y α (1 / 8) [i, j, k, l] := by
  obtain ⟨t, z, h1⟩ := gathers_three (inj3_of_nodup (List.Nodup.map hy hn)) ![α i, α j, α k]
  refine two_classes α (l := [i, j, k]) (m := [l]) h.2.2 ?_ ?_ ⟨t, z, α l + y l • t, ?_, ?_⟩
  · simp [← h.1, ← h.2.1]
  · simp
  · unlist; exact ⟨h1 0, h1 1, h1 2⟩
  · unlist; rw [sub_self, norm_zero]; norm_num

theorem shape_4_1 {i j k l m : ι} (hn : [i, j, k, l].Nodup)
    (h : x i = x j ∧ x i = x k ∧ x i = x l ∧ x i ≠ x m) : On x y α (3 / 16) [i, j, k, l, m] := by
  obtain ⟨t, z, h1⟩ := gathers_four (inj4 (List.Nodup.map hy hn)) ![α i, α j, α k, α l]
  refine two_classes α (l := [i, j, k, l]) (m := [m]) h.2.2.2 ?_ ?_ ⟨t, z, α m + y m • t, ?_, ?_⟩
  · simp [← h.1, ← h.2.1, ← h.2.2.1]
  · simp
  · unlist; exact ⟨h1 0, h1 1, h1 2, h1 3⟩
  · unlist; rw [sub_self, norm_zero]; norm_num

theorem shape_5_1 {i j k l m n : ι} (hn : [i, j, k, l, m].Nodup)
    (h : x i = x j ∧ x i = x k ∧ x i = x l ∧ x i = x m ∧ x i ≠ x n) :
    On x y α (1 / 4) [i, j, k, l, m, n] := by
  obtain ⟨t, z, h1⟩ := gathers_five (inj5 (List.Nodup.map hy hn)) ![α i, α j, α k, α l, α m]
  refine two_classes α (l := [i, j, k, l, m]) (m := [n]) h.2.2.2.2 ?_ ?_
    ⟨t, z, α n + y n • t, ?_, ?_⟩
  · simp [← h.1, ← h.2.1, ← h.2.2.1, ← h.2.2.2.1]
  · simp
  · unlist; exact ⟨h1 0, h1 1, h1 2, h1 3, h1 4⟩
  · unlist; rw [sub_self, norm_zero]; norm_num

theorem shape_2_2 {i j k l : ι} (hn : i ≠ j ∧ k ≠ l) (hne : |y i - y j| ≠ |y k - y l|)
    (h : x i = x j ∧ x k = x l ∧ x i ≠ x k) : On x y α (1 / 8) [i, j, k, l] := by
  obtain ⟨t, z, w, ρ₁, ρ₂, -, -, h1, h2, ⟨h3, h4⟩, h5, h6⟩ := exists_pairs hy α hn.1 hn.2 hne
  refine two_classes α (l := [i, j]) (m := [k, l]) h.2.2 ?_ ?_ ⟨t, z, w, ?_, ?_⟩
  · simp [← h.1]
  · simp [← h.2.1]
  · unlist; exact ⟨h3.trans h1, h4.trans h1⟩
  · unlist; exact ⟨h5.trans h2, h6.trans h2⟩

theorem shape_4_2 {i j k l m n : ι} (hn : [i, j, k, l].Nodup)
    (h : x i = x j ∧ x i = x k ∧ x i = x l ∧ x m = x n ∧ x i ≠ x m) :
    On x y α (1 / 4) [i, j, k, l, m, n] := by
  obtain ⟨t, z, h1⟩ := gathers_four (inj4 (List.Nodup.map hy hn)) ![α i, α j, α k, α l]
  obtain ⟨w, h2, h3⟩ := exists_mid_quarter (α m + y m • t) (α n + y n • t)
  have h4 : ∀ a, ‖![α i, α j, α k, α l] a + ![y i, y j, y k, y l] a • t - z‖ ≤ 1 / 4 :=
    fun a => (h1 a).trans (by norm_num)
  refine two_classes α (l := [i, j, k, l]) (m := [m, n]) h.2.2.2.2 ?_ ?_ ⟨t, z, w, ?_, ?_⟩
  · simp [← h.1, ← h.2.1, ← h.2.2.1]
  · simp [← h.2.2.2.1]
  · unlist; exact ⟨h4 0, h4 1, h4 2, h4 3⟩
  · unlist; exact ⟨h2, h3⟩

theorem shape_3_3 {i j k l m n : ι} (hn : [i, j, k].Nodup ∧ [l, m, n].Nodup)
    (h : x i = x j ∧ x i = x k ∧ x l = x m ∧ x l = x n ∧ x i ≠ x l) :
    On x y α (1 / 4) [i, j, k, l, m, n] := by
  have h1 := hn.1
  have h2 := hn.2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h2
  obtain ⟨t, z, w, h3, h4⟩ := triple_triple α (hy.ne h1.1.1) (hy.ne h1.1.2) (hy.ne h1.2.1)
    (hy.ne h2.1.1) (hy.ne h2.1.2) (hy.ne h2.2.1)
  refine two_classes α (l := [i, j, k]) (m := [l, m, n]) h.2.2.2.2 ?_ ?_ ⟨t, z, w, ?_, ?_⟩
  · simp [← h.1, ← h.2.1]
  · simp [← h.2.2.1, ← h.2.2.2.1]
  · unlist; exact h3
  · unlist; exact h4

/-! ### One pair and singletons -/

theorem shape_2_1_1 {i j k l : ι} (hn : i ≠ j)
    (h : x i = x j ∧ x i ≠ x k ∧ x i ≠ x l ∧ x k ≠ x l) : On x y α (1 / 8) [i, j, k, l] := by
  obtain ⟨t, ht⟩ := exists_meet (hy.ne hn) (α i) (α j)
  obtain ⟨s, c, h1⟩ := gathers_three (inj3 h.2.1 h.2.2.1 h.2.2.2)
    ![α i + y i • t, α k + y k • t, α l + y l • t]
  refine ⟨s, t, c, ?_⟩
  have h2 := h1 0
  unlist
  exact ⟨by simpa [add_right_comm] using h1 0, by simpa [add_right_comm, ht, h.1] using h1 0,
    by simpa [add_right_comm] using h1 1, by simpa [add_right_comm] using h1 2⟩

omit hy in
theorem pair_and_three {i j k l m : ι} (hn : y i ≠ y j)
    (h : x i = x j ∧ [x i, x k, x l, x m].Nodup) : On x y α (3 / 16) [i, j, k, l, m] := by
  obtain ⟨t, ht⟩ := exists_meet hn (α i) (α j)
  obtain ⟨s, c, h1⟩ := gathers_four (inj4 h.2)
    ![α i + y i • t, α k + y k • t, α l + y l • t, α m + y m • t]
  refine ⟨s, t, c, ?_⟩
  unlist
  exact ⟨by simpa [add_right_comm] using h1 0, by simpa [add_right_comm, ht, h.1] using h1 0,
    by simpa [add_right_comm] using h1 1, by simpa [add_right_comm] using h1 2,
    by simpa [add_right_comm] using h1 3⟩

theorem shape_2_1_1_1 {i j k l m : ι} (hn : i ≠ j)
    (h : x i = x j ∧ [x i, x k, x l, x m].Nodup) : On x y α (3 / 16) [i, j, k, l, m] :=
  pair_and_three α (hy.ne hn) h

theorem shape_2_1_1_1_1 {i j k l m n : ι} (hn : i ≠ j)
    (h : x i = x j ∧ [x i, x k, x l, x m, x n].Nodup) : On x y α (1 / 4) [i, j, k, l, m, n] := by
  obtain ⟨t, ht⟩ := exists_meet (hy.ne hn) (α i) (α j)
  obtain ⟨s, c, h1⟩ := gathers_five (inj5 h.2)
    ![α i + y i • t, α k + y k • t, α l + y l • t, α m + y m • t, α n + y n • t]
  refine ⟨s, t, c, ?_⟩
  unlist
  exact ⟨by simpa [add_right_comm] using h1 0, by simpa [add_right_comm, ht, h.1] using h1 0,
    by simpa [add_right_comm] using h1 1, by simpa [add_right_comm] using h1 2,
    by simpa [add_right_comm] using h1 3, by simpa [add_right_comm] using h1 4⟩

omit hy in
theorem On.subset {ρ : ℝ} {l l' : List ι} (h : On x y α ρ l) (hl : l' ⊆ l) : On x y α ρ l' :=
  let ⟨s, t, c, H⟩ := h; ⟨s, t, c, fun i hi => H i (hl hi)⟩

/-! ### A triple and a pair on two parallel lines -/

/-- Join the top of one line with the bottom of the other: this direction contains no other pair. -/
theorem shape_3_2 {i j k l m : ι} (hn : [i, j, k].Nodup ∧ l ≠ m)
    (h : x i = x j ∧ x i = x k ∧ x l = x m ∧ x i ≠ x l) :
    On x y α (3 / 16) [i, j, k, l, m] := by
  have key : ∀ {p j k q m : ι}, y j < y p → y k < y p → y j ≠ y k → y q < y m →
      x p = x j → x p = x k → x q = x m → x p ≠ x q → On x y α (3 / 16) [p, q, j, k, m] := by
    intro p j k q m h1 h2 h3 h4 h5 h6 h7 h8
    have hH : x p - x q ≠ 0 := sub_ne_zero.2 h8
    obtain ⟨s, t, c, H⟩ := pair_and_three (x := fun a => (x p - x q) * y a - (y p - y q) * x a)
      (y := x) α h8 (k := j) (l := k) (m := m) ⟨by ring, by
        have e1 : (x p - x q) * y p - (y p - y q) * x p - ((x p - x q) * y j - (y p - y q) * x j)
            = (x p - x q) * (y p - y j) := by rw [← h5]; ring
        have e2 : (x p - x q) * y p - (y p - y q) * x p - ((x p - x q) * y k - (y p - y q) * x k)
            = (x p - x q) * (y p - y k) := by rw [← h6]; ring
        have e3 : (x p - x q) * y p - (y p - y q) * x p - ((x p - x q) * y m - (y p - y q) * x m)
            = (x p - x q) * (y q - y m) := by rw [← h7]; ring
        have e4 : (x p - x q) * y j - (y p - y q) * x j - ((x p - x q) * y k - (y p - y q) * x k)
            = (x p - x q) * (y j - y k) := by rw [← h5, ← h6]; ring
        have e5 : (x p - x q) * y j - (y p - y q) * x j - ((x p - x q) * y m - (y p - y q) * x m)
            = (x p - x q) * ((y j - y p) + (y q - y m)) := by rw [← h5, ← h7]; ring
        have e6 : (x p - x q) * y k - (y p - y q) * x k - ((x p - x q) * y m - (y p - y q) * x m)
            = (x p - x q) * ((y k - y p) + (y q - y m)) := by rw [← h6, ← h7]; ring
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> rw [← sub_eq_zero] <;>
          first
          | rw [e1] | rw [e2] | rw [e3] | rw [e4] | rw [e5] | rw [e6]
        all_goals exact mul_ne_zero hH (by omega)⟩
    refine ⟨t - (y p - y q) • s, (x p - x q) • s, c, fun a ha => ?_⟩
    have := H a ha
    convert this using 2
    simp only [sub_smul, smul_sub, mul_smul]
    rw [smul_comm (x a) (y p) s, smul_comm (x a) (y q) s, smul_comm (y a) (x p) s,
      smul_comm (y a) (x q) s]
    abel
  have h1 := hn.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
  have a1 := hy.ne h1.1.1
  have a2 := hy.ne h1.1.2
  have a3 := hy.ne h1.2.1
  have a4 := hy.ne hn.2
  have b1 : (y j < y i ∧ y k < y i) ∨ (y i < y j ∧ y k < y j) ∨ (y i < y k ∧ y j < y k) := by omega
  rcases b1 with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases lt_or_gt_of_ne a4 with c3 | c3
  · refine (key (q := l) (m := m) c1 c2 a3 c3 ?_ ?_ ?_ ?_).subset α ?_ <;> first | omega | simp
  · refine (key (q := m) (m := l) c1 c2 a3 c3 ?_ ?_ ?_ ?_).subset α ?_ <;> first | omega | simp
  · refine (key (q := l) (m := m) c1 c2 a2 c3 ?_ ?_ ?_ ?_).subset α ?_ <;> first | omega | simp
  · refine (key (q := m) (m := l) c1 c2 a2 c3 ?_ ?_ ?_ ?_).subset α ?_ <;> first | omega | simp
  · refine (key (q := l) (m := m) c1 c2 a1 c3 ?_ ?_ ?_ ?_).subset α ?_ <;> first | omega | simp
  · refine (key (q := m) (m := l) c1 c2 a1 c3 ?_ ?_ ?_ ?_).subset α ?_ <;> first | omega | simp

/-! ### One wide class, the others gathered as points -/

theorem shape_3_1_1 {i j k l m : ι} (hn : [i, j, k].Nodup)
    (h : x i = x j ∧ x i = x k ∧ x i ≠ x l ∧ x i ≠ x m ∧ x l ≠ x m) :
    On x y α (3 / 16) [i, j, k, l, m] := by
  obtain ⟨t, z, h1⟩ := gathers_three (inj3_of_nodup (List.Nodup.map hy hn)) ![α i, α j, α k]
  obtain ⟨s, c, h2⟩ := gathers_three (inj3 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    ![z, α l + y l • t, α m + y m • t]
  obtain ⟨c', h3, h4⟩ := exists_wide (h2 0) (ρ₁ := 1 / 8) (R := 3 / 16) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨s, t, c', ?_⟩
  unlist
  refine ⟨h3 _ ((norm_ride rfl).trans_le (h1 0)), h3 _ ((norm_ride h.1.symm).trans_le (h1 1)),
    h3 _ ((norm_ride h.2.1.symm).trans_le (h1 2)), ?_, ?_⟩
  · rw [add_right_comm]; exact h4 _ (h2 1)
  · rw [add_right_comm]; exact h4 _ (h2 2)

theorem shape_4_1_1 {i j k l m n : ι} (hn : [i, j, k, l].Nodup)
    (h : x i = x j ∧ x i = x k ∧ x i = x l ∧ x i ≠ x m ∧ x i ≠ x n ∧ x m ≠ x n) :
    On x y α (1 / 4) [i, j, k, l, m, n] := by
  obtain ⟨t, z, h1⟩ := gathers_four (inj4 (List.Nodup.map hy hn)) ![α i, α j, α k, α l]
  obtain ⟨s, c, h2⟩ := gathers_three (inj3 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
    ![z, α m + y m • t, α n + y n • t]
  obtain ⟨c', h3, h4⟩ := exists_wide (h2 0) (ρ₁ := 3 / 16) (R := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨s, t, c', ?_⟩
  unlist
  refine ⟨h3 _ ((norm_ride rfl).trans_le (h1 0)), h3 _ ((norm_ride h.1.symm).trans_le (h1 1)),
    h3 _ ((norm_ride h.2.1.symm).trans_le (h1 2)),
    h3 _ ((norm_ride h.2.2.1.symm).trans_le (h1 3)), ?_, ?_⟩
  · rw [add_right_comm]; exact h4 _ (h2 1)
  · rw [add_right_comm]; exact h4 _ (h2 2)

theorem shape_3_1_1_1 {i j k l m n : ι} (hn : [i, j, k].Nodup)
    (h : x i = x j ∧ x i = x k ∧ [x i, x l, x m, x n].Nodup) :
    On x y α (1 / 4) [i, j, k, l, m, n] := by
  obtain ⟨t, z, h1⟩ := gathers_three (inj3_of_nodup (List.Nodup.map hy hn)) ![α i, α j, α k]
  obtain ⟨s, c, h2⟩ := gathers_four (inj4 h.2.2)
    ![z, α l + y l • t, α m + y m • t, α n + y n • t]
  obtain ⟨c', h3, h4⟩ := exists_wide (h2 0) (ρ₁ := 1 / 8) (R := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨s, t, c', ?_⟩
  unlist
  refine ⟨h3 _ ((norm_ride rfl).trans_le (h1 0)), h3 _ ((norm_ride h.1.symm).trans_le (h1 1)),
    h3 _ ((norm_ride h.2.1.symm).trans_le (h1 2)), ?_, ?_, ?_⟩
  · rw [add_right_comm]; exact h4 _ (h2 1)
  · rw [add_right_comm]; exact h4 _ (h2 2)
  · rw [add_right_comm]; exact h4 _ (h2 3)

/-! ### Two pairs and singletons -/

/-- The pair with the larger gap meets while the other one is on an arc of length `1 / 4`. -/
theorem exists_meet_near {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (hlt : |y k - y l| < |y i - y j|) : ∃ t w : Circ, α i + y i • t = α j + y j • t ∧
      ‖α k + y k • t - w‖ ≤ 1 / 8 ∧ ‖α l + y l • t - w‖ ≤ 1 / 8 := by
  obtain ⟨t, h1, h2⟩ := exists_meet_quarter α (hy.ne hij) (k := k) (l := l) fun h =>
    sub_ne_zero.2 (hy.ne hkl) (Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).2 h) hlt)
  obtain ⟨w, h3, h4⟩ := exists_mid (α k + y k • t) (α l + y l • t)
  exact ⟨t, w, h1, by linarith, by linarith⟩

theorem shape_2_2_1 {i j k l m : ι} (hn : i ≠ j ∧ k ≠ l) (hne : |y i - y j| ≠ |y k - y l|)
    (h : x i = x j ∧ x k = x l ∧ x i ≠ x k ∧ x i ≠ x m ∧ x k ≠ x m) :
    On x y α (3 / 16) [i, j, k, l, m] := by
  have key : ∀ {i j k l : ι}, i ≠ j → k ≠ l → |y k - y l| < |y i - y j| → x i = x j → x k = x l →
      x k ≠ x i → x k ≠ x m → x i ≠ x m → On x y α (3 / 16) [i, j, k, l, m] := by
    intro i j k l hij hkl hlt e1 e2 e3 e4 e5
    obtain ⟨t, w, h0, h1, h1'⟩ := exists_meet_near hy α hij hkl hlt
    obtain ⟨s, c, h2⟩ := gathers_three (inj3 e3 e4 e5) ![w, α i + y i • t, α m + y m • t]
    obtain ⟨c', h3, h4⟩ := exists_wide (h2 0) (ρ₁ := 1 / 8) (R := 3 / 16) (by norm_num)
      (by norm_num) (by norm_num)
    refine ⟨s, t, c', ?_⟩
    unlist
    refine ⟨?_, ?_, h3 _ ((norm_ride rfl).trans_le h1), h3 _ ((norm_ride e2.symm).trans_le h1'), ?_⟩
    · rw [add_right_comm]; exact h4 _ (h2 1)
    · rw [add_right_comm, ← h0, ← e1]; exact h4 _ (h2 1)
    · rw [add_right_comm]; exact h4 _ (h2 2)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (key hn.2 hn.1 hlt h.2.1 h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).subset α (by simp)
  · exact key hn.1 hn.2 hlt h.1 h.2.1 h.2.2.1.symm h.2.2.2.2 h.2.2.2.1

theorem shape_2_2_1_1 {i j k l m n : ι} (hn : i ≠ j ∧ k ≠ l) (hne : |y i - y j| ≠ |y k - y l|)
    (h : x i = x j ∧ x k = x l ∧ [x i, x k, x m, x n].Nodup) :
    On x y α (1 / 4) [i, j, k, l, m, n] := by
  have key : ∀ {i j k l : ι}, i ≠ j → k ≠ l → |y k - y l| < |y i - y j| → x i = x j → x k = x l →
      [x k, x i, x m, x n].Nodup → On x y α (1 / 4) [i, j, k, l, m, n] := by
    intro i j k l hij hkl hlt e1 e2 e3
    obtain ⟨t, w, h0, h1, h1'⟩ := exists_meet_near hy α hij hkl hlt
    obtain ⟨s, c, h2⟩ := gathers_four (inj4 e3)
      ![w, α i + y i • t, α m + y m • t, α n + y n • t]
    obtain ⟨c', h3, h4⟩ := exists_wide (h2 0) (ρ₁ := 1 / 8) (R := 1 / 4) (by norm_num)
      (by norm_num) (by norm_num)
    refine ⟨s, t, c', ?_⟩
    unlist
    refine ⟨?_, ?_, h3 _ ((norm_ride rfl).trans_le h1), h3 _ ((norm_ride e2.symm).trans_le h1'),
      ?_, ?_⟩
    · rw [add_right_comm]; exact h4 _ (h2 1)
    · rw [add_right_comm, ← h0, ← e1]; exact h4 _ (h2 1)
    · rw [add_right_comm]; exact h4 _ (h2 2)
    · rw [add_right_comm]; exact h4 _ (h2 3)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (key hn.2 hn.1 hlt h.2.1 h.1 h.2.2).subset α (by simp)
  · exact key hn.1 hn.2 hlt h.1 h.2.1 ((List.Perm.swap _ _ _).nodup_iff.1 h.2.2)

/-! ### Three classes with at least two wide ones -/

theorem shape_3_2_1 {i j k l m n : ι} (hn : [i, j, k].Nodup ∧ l ≠ m)
    (h : x i = x j ∧ x i = x k ∧ x l = x m ∧ x i ≠ x l ∧ x i ≠ x n ∧ x l ≠ x n) :
    On x y α (1 / 4) [i, j, k, l, m, n] := by
  have h1 := hn.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
  obtain ⟨t, z, w, ρ₁, ρ₂, hρ₁, hρ₂, hρ, ⟨g1, g2, g3⟩, g4, g5⟩ :=
    triple_pair α (hy.ne h1.1.1) (hy.ne h1.1.2) (hy.ne h1.2.1) (hy.ne hn.2)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
  -- once the two centres and the last runner are placed, all runners are placed
  have fin : ∀ s c : Circ, (∀ p, ‖p - (z + x i • s)‖ ≤ ρ₁ → ‖p - c‖ ≤ 1 / 4) →
      (∀ p, ‖p - (w + x l • s)‖ ≤ ρ₂ → ‖p - c‖ ≤ 1 / 4) →
      ‖α n + y n • t + x n • s - c‖ ≤ 1 / 4 → On x y α (1 / 4) [i, j, k, l, m, n] := by
    intro s c f1 f2 f3
    refine ⟨s, t, c, ?_⟩
    unlist
    exact ⟨f1 _ ((norm_ride rfl).trans_le g1), f1 _ ((norm_ride e1.symm).trans_le g2),
      f1 _ ((norm_ride e2.symm).trans_le g3), f2 _ ((norm_ride rfl).trans_le g4),
      f2 _ ((norm_ride e3.symm).trans_le g5), by rwa [add_right_comm]⟩
  obtain ⟨q, hq | hq | hq⟩ := exists_level e4 e5
  · obtain ⟨s, h2, h3⟩ := hq.meet e4 z w (α n + y n • t)
    exact fin s (z + x i • s) (fun p hp => hp.trans (by linarith))
      (fun p hp => (h2 ▸ hp).trans (by linarith)) h3
  · obtain ⟨s, h2, h3⟩ := hq.meet e5 z (α n + y n • t) w
    obtain ⟨c, h4, h5⟩ := exists_common (z + x i • s) (w + x l • s) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
      (R := 1 / 4) (by linarith) (by linarith) (by rw [norm_sub_rev]; linarith)
    exact fin s c h4 h5 (h4 _ (by rw [← h2, sub_self, norm_zero]; exact hρ₁))
  · obtain ⟨s, h2, h3⟩ := hq.meet e6 w (α n + y n • t) z
    obtain ⟨c, h4, h5⟩ := exists_common (z + x i • s) (w + x l • s) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
      (R := 1 / 4) (by linarith) (by linarith) (by linarith)
    exact fin s c h4 h5 (h5 _ (by rw [← h2, sub_self, norm_zero]; exact hρ₂))

theorem shape_2_2_2 {i j k l m n : ι} (hn : i ≠ j ∧ k ≠ l ∧ m ≠ n)
    (h : x i = x j ∧ x k = x l ∧ x m = x n ∧ x i ≠ x k ∧ x i ≠ x m ∧ x k ≠ x m) :
    On x y α (1 / 4) [i, j, k, l, m, n] := by
  have key : ∀ {q : ℕ} {i j k l m n : ι}, m ≠ n → x i = x j → x k = x l → x m = x n →
      x i ≠ x k → Level q (x i) (x k) (x m) → On x y α (1 / 4) [i, j, k, l, m, n] := by
    intro q i j k l m n hmn e1 e2 e3 e4 hq
    obtain ⟨t, ht⟩ := exists_meet (hy.ne hmn) (α m) (α n)
    obtain ⟨z, h1, h2⟩ := exists_mid_quarter (α i + y i • t) (α j + y j • t)
    obtain ⟨w, h3, h4⟩ := exists_mid_quarter (α k + y k • t) (α l + y l • t)
    obtain ⟨s, h5, h6⟩ := hq.meet e4 z w (α m + y m • t)
    refine ⟨s, t, z + x i • s, ?_⟩
    unlist
    exact ⟨(norm_ride rfl).trans_le h1, (norm_ride e1.symm).trans_le h2,
      by rw [h5]; exact (norm_ride rfl).trans_le h3,
      by rw [h5]; exact (norm_ride e2.symm).trans_le h4,
      by rwa [add_right_comm], by rwa [add_right_comm, ← ht, ← e3]⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
  obtain ⟨q, hq | hq | hq⟩ := exists_level e4 e5
  · exact key hn.2.2 e1 e2 e3 e4 hq
  · exact (key hn.2.1 e1 e3 e2 e5 hq).subset α (by simp)
  · exact (key hn.1 e2 e3 e1 e6 hq).subset α (by simp)

end

/-! ### All cases -/

theorem Longest.reindex {ι κ : Type*} {x y : ι → ℤ} (h : Longest x y) (e : κ ≃ ι) :
    Longest (x ∘ e) (y ∘ e) := by
  obtain ⟨i, j, hij, hx, hL⟩ := h
  refine ⟨e.symm i, e.symm j, e.symm.injective.ne hij, by simpa using hx, fun k l hkl => ?_⟩
  simpa [Equiv.eq_symm_apply] using hL (e k) (e l) (by simpa using hkl)

theorem Gathers₂.reindex {ι κ : Type*} {x y : ι → ℤ} {ρ : ℝ} (e : κ ≃ ι)
    (h : Gathers₂ (x ∘ e) (y ∘ e) ρ) : Gathers₂ x y ρ := by
  intro α
  obtain ⟨s, t, c, H⟩ := h (α ∘ e)
  exact ⟨s, t, c, fun i => by simpa using H (e.symm i)⟩

/-- Reduction to a monotone first coordinate. -/
theorem gathers₂_of_monotone {k : ℕ} {ρ : ℝ} (h : ∀ x y : Fin k → ℤ, Monotone x →
      Function.Injective y → (∃ i j, x i ≠ x j) → Longest x y → Gathers₂ x y ρ)
    {x y : Fin k → ℤ} (hy : Function.Injective y) (hx : ∃ i j, x i ≠ x j) (hL : Longest x y) :
    Gathers₂ x y ρ := by
  refine Gathers₂.reindex (Tuple.sort x) (h _ _ (Tuple.monotone_sort x)
    (hy.comp (Tuple.sort x).injective) ?_ (hL.reindex _))
  obtain ⟨i, j, hij⟩ := hx
  exact ⟨(Tuple.sort x).symm i, (Tuple.sort x).symm j, by simpa using hij⟩

/-- Equalities and inequalities of the first coordinate. -/
macro "labels" : tactic => `(tactic| first | omega |
  (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]; omega))

/-- The two listed pairs are the only pairs in one class. -/
macro "pairs_only" : tactic => `(tactic|
  (refine ⟨fun a b hab h => ?_, by decide, by decide, by decide⟩
   fin_cases a <;> fin_cases b <;> first
    | exact absurd hab (by decide)
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩
    | (exfalso; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h; omega)))

/-- Four vectors with a constant form on a pair, but not on all: an arc of length `1 / 4`. -/
theorem gathers₂_four {x y : Fin 4 → ℤ} (hy : Function.Injective y) (hx : ∃ i j, x i ≠ x j)
    (hL : Longest x y) : Gathers₂ x y (1 / 8) := by
  refine gathers₂_of_monotone (fun x y hm hy hx hL α => ?_) hy hx hL
  have fin : ∀ l : List (Fin 4), (∀ i, i ∈ l) → On x y α (1 / 8) l →
      ∃ s t c : Circ, ∀ i, ‖α i + x i • s + y i • t - c‖ ≤ 1 / 8 :=
    fun l hl ⟨s, t, c, H⟩ => ⟨s, t, c, fun i => H i (hl i)⟩
  have hc : ¬(x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3) := by
    rintro ⟨h1, h2, h3⟩
    have h : ∀ i, x i = x 0 := by intro i; fin_cases i <;> simp <;> omega
    obtain ⟨i, j, hij⟩ := hx
    exact hij ((h i).trans (h j).symm)
  have hd : x 0 = x 1 ∨ x 1 = x 2 ∨ x 2 = x 3 := by
    obtain ⟨i, j, hij, hxij, -⟩ := hL
    by_contra hcon
    have hs : StrictMono x := Fin.strictMono_iff_lt_succ.2 fun i => by
      have := hm (Fin.castSucc_lt_succ (i := i)).le
      fin_cases i <;> simp at this ⊢ <;> omega
    exact hij (hs.injective hxij)
  rcases (hm (show (0 : Fin 4) ≤ 1 by decide)).eq_or_lt with h0 | h0 <;>
  rcases (hm (show (1 : Fin 4) ≤ 2 by decide)).eq_or_lt with h1 | h1 <;>
  rcases (hm (show (2 : Fin 4) ≤ 3 by decide)).eq_or_lt with h2 | h2
  · omega
  · exact fin _ (by decide) (shape_3_1 hy α (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_2 hy α (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
      (hL.ne (i := 0) (j := 1) (k := 2) (l := 3) (by pairs_only)) (by labels))
  · exact fin _ (by decide) (shape_2_1_1 hy α (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_1 hy α (i := 1) (j := 2) (k := 3) (l := 0) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_1_1 hy α (i := 1) (j := 2) (k := 0) (l := 3) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_1_1 hy α (i := 2) (j := 3) (k := 0) (l := 1) (by decide)
      (by labels))
  · exact absurd hd (by omega)

/-- Five vectors: an arc of length `3 / 8`. -/
theorem gathers₂_five {x y : Fin 5 → ℤ} (hy : Function.Injective y) (hx : ∃ i j, x i ≠ x j)
    (hL : Longest x y) : Gathers₂ x y (3 / 16) := by
  refine gathers₂_of_monotone (fun x y hm hy hx hL α => ?_) hy hx hL
  have fin : ∀ l : List (Fin 5), (∀ i, i ∈ l) → On x y α (3 / 16) l →
      ∃ s t c : Circ, ∀ i, ‖α i + x i • s + y i • t - c‖ ≤ 3 / 16 :=
    fun l hl ⟨s, t, c, H⟩ => ⟨s, t, c, fun i => H i (hl i)⟩
  have hc : ¬(x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3 ∧ x 3 = x 4) := by
    rintro ⟨h1, h2, h3, h4⟩
    have h : ∀ i, x i = x 0 := by intro i; fin_cases i <;> simp <;> omega
    obtain ⟨i, j, hij⟩ := hx
    exact hij ((h i).trans (h j).symm)
  have hd : x 0 = x 1 ∨ x 1 = x 2 ∨ x 2 = x 3 ∨ x 3 = x 4 := by
    obtain ⟨i, j, hij, hxij, -⟩ := hL
    by_contra hcon
    have hs : StrictMono x := Fin.strictMono_iff_lt_succ.2 fun i => by
      have := hm (Fin.castSucc_lt_succ (i := i)).le
      fin_cases i <;> simp at this ⊢ <;> omega
    exact hij (hs.injective hxij)
  rcases (hm (show (0 : Fin 5) ≤ 1 by decide)).eq_or_lt with h0 | h0 <;>
  rcases (hm (show (1 : Fin 5) ≤ 2 by decide)).eq_or_lt with h1 | h1 <;>
  rcases (hm (show (2 : Fin 5) ≤ 3 by decide)).eq_or_lt with h2 | h2 <;>
  rcases (hm (show (3 : Fin 5) ≤ 4 by decide)).eq_or_lt with h3 | h3
  · omega
  · exact fin _ (by decide) (shape_4_1 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_2 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_1_1 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_2 hy α (i := 2) (j := 3) (k := 4) (l := 0) (m := 1) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_2_1 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (by decide)
      (hL.ne (i := 0) (j := 1) (k := 2) (l := 3) (by pairs_only)) (by labels))
  · exact fin _ (by decide) (shape_2_2_1 hy α (i := 0) (j := 1) (k := 3) (l := 4) (m := 2) (by decide)
      (hL.ne (i := 0) (j := 1) (k := 3) (l := 4) (by pairs_only)) (by labels))
  · exact fin _ (by decide) (shape_2_1_1_1 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_4_1 hy α (i := 1) (j := 2) (k := 3) (l := 4) (m := 0) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_1_1 hy α (i := 1) (j := 2) (k := 3) (l := 0) (m := 4) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_2_1 hy α (i := 1) (j := 2) (k := 3) (l := 4) (m := 0) (by decide)
      (hL.ne (i := 1) (j := 2) (k := 3) (l := 4) (by pairs_only)) (by labels))
  · exact fin _ (by decide) (shape_2_1_1_1 hy α (i := 1) (j := 2) (k := 0) (l := 3) (m := 4) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_1_1 hy α (i := 2) (j := 3) (k := 4) (l := 0) (m := 1) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_1_1_1 hy α (i := 2) (j := 3) (k := 0) (l := 1) (m := 4) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_1_1_1 hy α (i := 3) (j := 4) (k := 0) (l := 1) (m := 2) (by decide)
      (by labels))
  · exact absurd hd (by omega)

/-- Six vectors: a semicircle. -/
theorem gathers₂_six {x y : Fin 6 → ℤ} (hy : Function.Injective y) (hx : ∃ i j, x i ≠ x j)
    (hL : Longest x y) : Gathers₂ x y (1 / 4) := by
  refine gathers₂_of_monotone (fun x y hm hy hx hL α => ?_) hy hx hL
  have fin : ∀ l : List (Fin 6), (∀ i, i ∈ l) → On x y α (1 / 4) l →
      ∃ s t c : Circ, ∀ i, ‖α i + x i • s + y i • t - c‖ ≤ 1 / 4 :=
    fun l hl ⟨s, t, c, H⟩ => ⟨s, t, c, fun i => H i (hl i)⟩
  have hc : ¬(x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3 ∧ x 3 = x 4 ∧ x 4 = x 5) := by
    rintro ⟨h1, h2, h3, h4, h5⟩
    have h : ∀ i, x i = x 0 := by intro i; fin_cases i <;> simp <;> omega
    obtain ⟨i, j, hij⟩ := hx
    exact hij ((h i).trans (h j).symm)
  have hd : x 0 = x 1 ∨ x 1 = x 2 ∨ x 2 = x 3 ∨ x 3 = x 4 ∨ x 4 = x 5 := by
    obtain ⟨i, j, hij, hxij, -⟩ := hL
    by_contra hcon
    have hs : StrictMono x := Fin.strictMono_iff_lt_succ.2 fun i => by
      have := hm (Fin.castSucc_lt_succ (i := i)).le
      fin_cases i <;> simp at this ⊢ <;> omega
    exact hij (hs.injective hxij)
  rcases (hm (show (0 : Fin 6) ≤ 1 by decide)).eq_or_lt with h0 | h0 <;>
  rcases (hm (show (1 : Fin 6) ≤ 2 by decide)).eq_or_lt with h1 | h1 <;>
  rcases (hm (show (2 : Fin 6) ≤ 3 by decide)).eq_or_lt with h2 | h2 <;>
  rcases (hm (show (3 : Fin 6) ≤ 4 by decide)).eq_or_lt with h3 | h3 <;>
  rcases (hm (show (4 : Fin 6) ≤ 5 by decide)).eq_or_lt with h4 | h4
  · omega
  · exact fin _ (by decide) (shape_5_1 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_4_2 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_4_1_1 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_3 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_2_1 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_2_1 hy α (i := 0) (j := 1) (k := 2) (l := 4) (m := 5) (n := 3) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_1_1_1 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_4_2 hy α (i := 2) (j := 3) (k := 4) (l := 5) (m := 0) (n := 1) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_2_1 hy α (i := 2) (j := 3) (k := 4) (l := 0) (m := 1) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_2_2 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_2_1_1 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (n := 5) (by decide)
      (hL.ne (i := 0) (j := 1) (k := 2) (l := 3) (by pairs_only)) (by labels))
  · exact fin _ (by decide) (shape_3_2_1 hy α (i := 3) (j := 4) (k := 5) (l := 0) (m := 1) (n := 2) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_2_1_1 hy α (i := 0) (j := 1) (k := 3) (l := 4) (m := 2) (n := 5) (by decide)
      (hL.ne (i := 0) (j := 1) (k := 3) (l := 4) (by pairs_only)) (by labels))
  · exact fin _ (by decide) (shape_2_2_1_1 hy α (i := 0) (j := 1) (k := 4) (l := 5) (m := 2) (n := 3) (by decide)
      (hL.ne (i := 0) (j := 1) (k := 4) (l := 5) (by pairs_only)) (by labels))
  · exact fin _ (by decide) (shape_2_1_1_1_1 hy α (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_5_1 hy α (i := 1) (j := 2) (k := 3) (l := 4) (m := 5) (n := 0) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_4_1_1 hy α (i := 1) (j := 2) (k := 3) (l := 4) (m := 0) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_2_1 hy α (i := 1) (j := 2) (k := 3) (l := 4) (m := 5) (n := 0) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_1_1_1 hy α (i := 1) (j := 2) (k := 3) (l := 0) (m := 4) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_2_1 hy α (i := 3) (j := 4) (k := 5) (l := 1) (m := 2) (n := 0) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_2_1_1 hy α (i := 1) (j := 2) (k := 3) (l := 4) (m := 0) (n := 5) (by decide)
      (hL.ne (i := 1) (j := 2) (k := 3) (l := 4) (by pairs_only)) (by labels))
  · exact fin _ (by decide) (shape_2_2_1_1 hy α (i := 1) (j := 2) (k := 4) (l := 5) (m := 0) (n := 3) (by decide)
      (hL.ne (i := 1) (j := 2) (k := 4) (l := 5) (by pairs_only)) (by labels))
  · exact fin _ (by decide) (shape_2_1_1_1_1 hy α (i := 1) (j := 2) (k := 0) (l := 3) (m := 4) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_4_1_1 hy α (i := 2) (j := 3) (k := 4) (l := 5) (m := 0) (n := 1) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_1_1_1 hy α (i := 2) (j := 3) (k := 4) (l := 0) (m := 1) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_2_1_1 hy α (i := 2) (j := 3) (k := 4) (l := 5) (m := 0) (n := 1) (by decide)
      (hL.ne (i := 2) (j := 3) (k := 4) (l := 5) (by pairs_only)) (by labels))
  · exact fin _ (by decide) (shape_2_1_1_1_1 hy α (i := 2) (j := 3) (k := 0) (l := 1) (m := 4) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_3_1_1_1 hy α (i := 3) (j := 4) (k := 5) (l := 0) (m := 1) (n := 2) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_1_1_1_1 hy α (i := 3) (j := 4) (k := 0) (l := 1) (m := 2) (n := 5) (by decide)
      (by labels))
  · exact fin _ (by decide) (shape_2_1_1_1_1 hy α (i := 4) (j := 5) (k := 0) (l := 1) (m := 2) (n := 3) (by decide)
      (by labels))
  · exact absurd hd (by omega)

end Paper2
