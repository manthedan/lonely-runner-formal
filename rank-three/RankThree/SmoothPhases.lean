module

public import RankThree.SmoothFourier
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Finite partition according to the phases of the large Fourier coefficients.
The number of parts depends only on the requested accuracy. -/

public section
namespace RankThree.Smooth
open Finset

private theorem floor_close {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : ⌊x⌋₊ = ⌊y⌋₊) :
    |x-y| ≤ 1 := by
  have hx' := Nat.floor_le hx
  have hx'' := Nat.lt_floor_add_one x
  rw [he] at hx' hx''
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le hy, Nat.lt_floor_add_one y]

/-- Divide each coordinate of the unit disk into cells of width 1/(2L).
The endpoint at 1 gets its own cell, giving (4L+1)² possible codes. -/
private theorem phase_net (L : ℕ) (hL : 1 ≤ L) :
    ∃ f : {z : ℂ // ‖z‖ = 1} → Fin ((4*L+1)^2), ∀ u v, f u = f v →
      (L:ℝ) * ‖u.val - v.val‖ ≤ 1 := by
  have h : (0:ℝ) < L := by exact_mod_cast hL
  let scale (x : ℝ) := 2*(L:ℝ)*(x+1)
  have hs (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ scale x ∧ scale x ≤ ↑(4*L : ℕ) := by
    obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
    unfold scale
    push_cast
    constructor
    · exact mul_nonneg (by positivity) (by linarith)
    · nlinarith
  let cell (x : ℝ) (hx : |x| ≤ 1) : Fin (4*L+1) :=
    ⟨⌊scale x⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (hs x hx).2)⟩
  have close (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (he : cell x hx = cell y hy) :
      2*(L:ℝ)*|x-y| ≤ 1 := by
    have hh := floor_close (hs x hx).1 (hs y hy).1 (congrArg Fin.val he)
    rw [show scale x - scale y = 2*(L:ℝ)*(x-y) by unfold scale; ring,
      abs_mul, abs_of_pos (show 0 < 2*(L:ℝ) by positivity)] at hh
    exact hh
  let code (z : {z : ℂ // ‖z‖ = 1}) :=
    (cell z.val.re ((Complex.abs_re_le_norm _).trans_eq z.property),
     cell z.val.im ((Complex.abs_im_le_norm _).trans_eq z.property))
  rw [sq]
  refine ⟨fun z => finProdFinEquiv (code z), ?_⟩
  intro u v huv
  have he := finProdFinEquiv.injective huv
  have hr := close _ _ ((Complex.abs_re_le_norm _).trans_eq u.property)
    ((Complex.abs_re_le_norm _).trans_eq v.property) (congrArg Prod.fst he)
  have hi := close _ _ ((Complex.abs_im_le_norm _).trans_eq u.property)
    ((Complex.abs_im_le_norm _).trans_eq v.property) (congrArg Prod.snd he)
  refine (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) h.le).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem mass_bound (S : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖∑ x ∈ S, ψ x‖ ^ 2 ≤ (Fintype.card G : ℝ)^2 := by
  rw [mass_sum, sq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast S.card_le_univ) (Nat.cast_nonneg _)

private theorem large_count (S : Finset G) (L : ℕ)
    (A : Finset (AddChar G ℂ))
    (hA : ∀ ψ ∈ A, (Fintype.card G : ℝ) ≤ (2*(L:ℝ)) * ‖∑ x ∈ S, ψ x‖) :
    A.card ≤ (2*L)^2 := by
  let N := (Fintype.card G : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have h : (A.card : ℝ) ≤ (2*(L:ℝ))^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hN)
    calc
      _ = ∑ _ ∈ A, N^2 := by simp
      _ ≤ ∑ ψ ∈ A, (2*(L:ℝ))^2 * ‖∑ x ∈ S, ψ x‖ ^ 2 := by
        refine sum_le_sum fun ψ hψ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ hN.le (hA ψ hψ) 2
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
          (mass_bound S)
  exact_mod_cast h

/-- At most (2L)² characters require phase control. Each has (4L+1)² codes. -/
theorem phase_partition_explicit (L : ℕ) (hL : 1 ≤ L) :
    ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G),
      ∃ f : G → Fin (((4*L+1)^2) ^ (2*L)^2), ∀ u v, f u = f v → ∀ ψ : AddChar G ℂ,
        (L : ℝ) * ‖ψ u - ψ v‖ * ‖∑ x ∈ S, ψ x‖ ≤ Fintype.card G := by
  classical
  let P := (4*L+1)^2
  have hp : 0 < P := by unfold P; positivity
  obtain ⟨g, hg⟩ := phase_net L hL
  intro G _ _ _ S
  let A := univ.filter fun ψ : AddChar G ℂ =>
    (Fintype.card G : ℝ) ≤ (2*(L:ℝ)) * ‖∑ x ∈ S, ψ x‖
  have ha := large_count S L A (fun _ h => (mem_filter.mp h).2)
  have hcard : Fintype.card (A → Fin P) ≤ Fintype.card (Fin (P ^ (2*L)^2)) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_le_pow_right hp ha
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le hcard
  let code (x : G) (ψ : A) := g ⟨ψ.val x, ψ.val.norm_apply x⟩
  refine ⟨fun x => E (code x), ?_⟩
  intro u v huv ψ
  by_cases hψ : ψ ∈ A
  · have he := congrFun (E.injective huv) (⟨ψ,hψ⟩ : A)
    have hh := hg ⟨ψ u, ψ.norm_apply u⟩ ⟨ψ v, ψ.norm_apply v⟩ he
    calc
      _ ≤ 1 * ‖∑ x ∈ S, ψ x‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        exact (norm_sum_le _ _).trans (by simp [AddChar.norm_apply, S.card_le_univ])
  · have hh : (2*(L:ℝ)) * ‖∑ x ∈ S, ψ x‖ ≤ Fintype.card G :=
      le_of_not_ge fun h => hψ (mem_filter.mpr ⟨mem_univ _, h⟩)
    apply le_trans _ hh
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa only [AddChar.norm_apply, one_add_one_eq_two] using norm_sub_le (ψ u) (ψ v)

theorem phase_partition (L : ℕ) (hL : 1 ≤ L) :
    ∃ C : ℕ, ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G),
      ∃ f : G → Fin C, ∀ u v, f u = f v → ∀ ψ : AddChar G ℂ,
        (L : ℝ) * ‖ψ u - ψ v‖ * ‖∑ x ∈ S, ψ x‖ ≤ Fintype.card G :=
  ⟨((4*L+1)^2) ^ (2*L)^2, phase_partition_explicit L hL⟩

end RankThree.Smooth
