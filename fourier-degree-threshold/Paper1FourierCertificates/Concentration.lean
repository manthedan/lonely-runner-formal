module

public import Paper1FourierCertificates.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Lemma 5.9: separated sets under a product measure

For independent integers `X₁, …, X_m` bounded by `D`, an `ℓ¹`-Lipschitz function of `X` has
exponential moments controlled by the second moments of the `Xᵢ`. Two sets of frequencies at
`ℓ¹`-distance at least `ρ` can therefore not both have large probability. The measure is a product
of weights `μ i` on finite sets `s i`, and the proof is an induction on `m` instead of the
martingale differences of the manuscript. -/

@[expose] public section
noncomputable section

namespace Paper1

open Finset

/-! ### One coordinate -/

/-- If `|l| ≤ D` on `s`, `∑ μ(l) l² ≤ V` and `2 D |θ| ≤ 1`, then `E e^{θ g} ≤ e^{θ E g + θ² V}` for a
`1`-Lipschitz function `g`. -/
theorem sum_exp_lipschitz_le {s : Finset ℤ} {μ : ℤ → ℝ} (h0 : ∀ l ∈ s, 0 ≤ μ l)
    (h1 : ∑ l ∈ s, μ l = 1) {D V : ℝ} (hD : ∀ l ∈ s, |(l : ℝ)| ≤ D)
    (hV : ∑ l ∈ s, μ l * (l : ℝ) ^ 2 ≤ V) {θ : ℝ} (hθ : |θ| * (2 * D) ≤ 1) {g : ℤ → ℝ}
    (hg : ∀ l l' : ℤ, |g l - g l'| ≤ |(l : ℝ) - l'|) :
    ∑ l ∈ s, μ l * Real.exp (θ * g l) ≤
      Real.exp (θ * ∑ l ∈ s, μ l * g l + θ ^ 2 * V) := by
  set G := ∑ l ∈ s, μ l * g l with hG
  have hdev (l : ℤ) (hl : l ∈ s) : |g l - G| ≤ 2 * D := by
    have e : g l - G = ∑ k ∈ s, μ k * (g l - g k) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, hG]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun k => μ k * (2 * D)) fun k hk => ?_).trans
      (by rw [← Finset.sum_mul, h1, one_mul])
    rw [abs_mul, abs_of_nonneg (h0 k hk)]
    refine mul_le_mul_of_nonneg_left ((hg l k).trans ((abs_sub _ _).trans ?_)) (h0 k hk)
    linarith [hD l hl, hD k hk]
  have hexp (l : ℤ) (hl : l ∈ s) :
      Real.exp (θ * (g l - G)) ≤ 1 + θ * (g l - G) + θ ^ 2 * (g l - G) ^ 2 := by
    have h2 : |θ * (g l - G)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hdev l hl) (abs_nonneg θ)).trans hθ
    have h3 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h2)).2
    rw [mul_pow] at h3
    linarith
  have hvar : ∑ l ∈ s, μ l * (g l - G) ^ 2 ≤ V := by
    have e : ∑ l ∈ s, μ l * (g l - G) ^ 2 =
        ∑ l ∈ s, μ l * (g l - g 0) ^ 2 - (G - g 0) ^ 2 := by
      have e1 (l : ℤ) : μ l * (g l - G) ^ 2 =
          μ l * (g l - g 0) ^ 2 - 2 * (G - g 0) * (μ l * g l) + (G ^ 2 - g 0 ^ 2) * μ l := by ring
      simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, ← hG]
      ring
    have h2 : ∑ l ∈ s, μ l * (g l - g 0) ^ 2 ≤ ∑ l ∈ s, μ l * (l : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (h0 l hl)
      have := hg l 0
      rw [Int.cast_zero, sub_zero] at this
      exact sq_le_sq.mpr this
    rw [e]
    linarith [sq_nonneg (G - g 0)]
  have hsum : ∑ l ∈ s, μ l * Real.exp (θ * (g l - G)) ≤ 1 + θ ^ 2 * V := by
    calc ∑ l ∈ s, μ l * Real.exp (θ * (g l - G))
        ≤ ∑ l ∈ s, μ l * (1 + θ * (g l - G) + θ ^ 2 * (g l - G) ^ 2) :=
          Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hexp l hl) (h0 l hl)
      _ = 1 + θ ^ 2 * ∑ l ∈ s, μ l * (g l - G) ^ 2 := by
          have e1 (l : ℤ) : μ l * (1 + θ * (g l - G) + θ ^ 2 * (g l - G) ^ 2) =
              (1 - θ * G) * μ l + θ * (μ l * g l) + θ ^ 2 * (μ l * (g l - G) ^ 2) := by ring
          simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, h1, ← hG]
          ring
      _ ≤ 1 + θ ^ 2 * V := by linarith [mul_le_mul_of_nonneg_left hvar (sq_nonneg θ)]
  have e (l : ℤ) : μ l * Real.exp (θ * g l) =
      Real.exp (θ * G) * (μ l * Real.exp (θ * (g l - G))) := by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  simp only [e, ← Finset.mul_sum]
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (Real.exp_nonneg _)
  linarith [Real.add_one_le_exp (θ ^ 2 * V)]

/-! ### Products -/

/-- Summing over a product of finite sets, first coordinate first. -/
theorem sum_piFinset_succ {A : Type*} [AddCommMonoid A] {m : ℕ} (s : Fin (m + 1) → Finset ℤ)
    (F : (Fin (m + 1) → ℤ) → A) :
    ∑ n ∈ Fintype.piFinset s, F n =
      ∑ l ∈ s 0, ∑ n ∈ Fintype.piFinset fun i => s i.succ, F (Fin.cons l n) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun n _ => (n 0, Fin.tail n)) (fun q _ => Fin.cons q.1 q.2)
    ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Fintype.mem_piFinset] at hn
    rw [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hn 0, fun i => hn i.succ⟩
  · rintro ⟨l, n⟩ hq
    rw [Finset.mem_product, Fintype.mem_piFinset] at hq
    rw [Fintype.mem_piFinset]
    exact Fin.cases (by simpa using hq.1) fun i => by simpa using hq.2 i
  · intro n _; simp
  · rintro ⟨l, n⟩ _; simp
  · intro n _; simp

/-- The product weight `∏ᵢ μᵢ(nᵢ)`. -/
def pw {m : ℕ} (μ : Fin m → ℤ → ℝ) (n : Fin m → ℤ) : ℝ := ∏ i, μ i (n i)

theorem pw_cons {m : ℕ} (μ : Fin (m + 1) → ℤ → ℝ) (l : ℤ) (n : Fin m → ℤ) :
    pw μ (Fin.cons l n) = μ 0 l * pw (fun i => μ i.succ) n := by
  simp only [pw, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem pw_nonneg {m : ℕ} {s : Fin m → Finset ℤ} {μ : Fin m → ℤ → ℝ}
    (h0 : ∀ i, ∀ l ∈ s i, 0 ≤ μ i l) {n : Fin m → ℤ} (hn : n ∈ Fintype.piFinset s) :
    0 ≤ pw μ n :=
  Finset.prod_nonneg fun i _ => h0 i _ (Fintype.mem_piFinset.mp hn i)

theorem sum_pw {m : ℕ} {s : Fin m → Finset ℤ} {μ : Fin m → ℤ → ℝ}
    (h1 : ∀ i, ∑ l ∈ s i, μ i l = 1) : ∑ n ∈ Fintype.piFinset s, pw μ n = 1 := by
  simp only [pw]
  rw [← Finset.prod_univ_sum]
  exact Finset.prod_eq_one fun i _ => h1 i

theorem l1_cons_sub {m : ℕ} (l l' : ℤ) (n n' : Fin m → ℤ) :
    l1 ((Fin.cons l n : Fin (m + 1) → ℤ) - Fin.cons l' n') = (l - l').natAbs + l1 (n - n') := by
  simp only [l1, Fin.sum_univ_succ, Pi.sub_apply, Fin.cons_zero, Fin.cons_succ]

theorem l1_cast {m : ℕ} (n : Fin m → ℤ) : (l1 n : ℝ) = ∑ i, |(n i : ℝ)| := by
  rw [l1, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_natAbs, Int.cast_abs]

/-- `E e^{θ f(X)} ≤ e^{θ E f(X) + m θ² V}` for an `ℓ¹`-Lipschitz function `f` of independent
coordinates with `|Xᵢ| ≤ D` and `E Xᵢ² ≤ V`, when `2 D |θ| ≤ 1`. -/
theorem sum_pw_exp_le {D V θ : ℝ} (hθ : |θ| * (2 * D) ≤ 1) {m : ℕ} {s : Fin m → Finset ℤ}
    {μ : Fin m → ℤ → ℝ} (h0 : ∀ i, ∀ l ∈ s i, 0 ≤ μ i l) (h1 : ∀ i, ∑ l ∈ s i, μ i l = 1)
    (hD : ∀ i, ∀ l ∈ s i, |(l : ℝ)| ≤ D) (hV : ∀ i, ∑ l ∈ s i, μ i l * (l : ℝ) ^ 2 ≤ V)
    {f : (Fin m → ℤ) → ℝ} (hf : ∀ n n', |f n - f n'| ≤ l1 (n - n')) :
    ∑ n ∈ Fintype.piFinset s, pw μ n * Real.exp (θ * f n) ≤
      Real.exp (θ * ∑ n ∈ Fintype.piFinset s, pw μ n * f n + m * (θ ^ 2 * V)) := by
  induction m with
  | zero =>
    have e : Fintype.piFinset s = {Fin.elim0} := by
      ext n
      rw [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩
    rw [e]
    simp [pw]
  | succ m ih =>
    set s' : Fin m → Finset ℤ := fun i => s i.succ
    set μ' : Fin m → ℤ → ℝ := fun i => μ i.succ
    set g : ℤ → ℝ := fun l => ∑ n ∈ Fintype.piFinset s', pw μ' n * f (Fin.cons l n) with hg
    have hs : ∑ n ∈ Fintype.piFinset s', pw μ' n = 1 := sum_pw fun i => h1 i.succ
    have hlip (l l' : ℤ) : |g l - g l'| ≤ |(l : ℝ) - l'| := by
      simp only [hg]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun n => pw μ' n * |(l : ℝ) - l'|) fun n hn => ?_).trans
        (by rw [← Finset.sum_mul, hs, one_mul])
      have hp := pw_nonneg (μ := μ') (fun i => h0 i.succ) hn
      rw [← mul_sub, abs_mul, abs_of_nonneg hp]
      refine mul_le_mul_of_nonneg_left ((hf _ _).trans (le_of_eq ?_)) hp
      rw [l1_cons_sub, sub_self, show l1 (0 : Fin m → ℤ) = 0 by simp [l1], add_zero,
        Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    have hin (l : ℤ) : ∑ n ∈ Fintype.piFinset s', pw μ' n * Real.exp (θ * f (Fin.cons l n)) ≤
        Real.exp (θ * g l + m * (θ ^ 2 * V)) := by
      refine ih (fun i => h0 i.succ) (fun i => h1 i.succ) (fun i => hD i.succ)
        (fun i => hV i.succ) fun n n' => (hf _ _).trans (le_of_eq ?_)
      rw [l1_cons_sub, sub_self, Int.natAbs_zero, zero_add]
    have hone := sum_exp_lipschitz_le (h0 0) (h1 0) (hD 0) (hV 0) hθ hlip
    rw [sum_piFinset_succ, sum_piFinset_succ]
    simp only [pw_cons, mul_assoc, ← Finset.mul_sum]
    calc ∑ l ∈ s 0, μ 0 l * ∑ n ∈ Fintype.piFinset s', pw μ' n * Real.exp (θ * f (Fin.cons l n))
        ≤ ∑ l ∈ s 0, μ 0 l * Real.exp (θ * g l + m * (θ ^ 2 * V)) :=
          Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hin l) (h0 0 l hl)
      _ = (∑ l ∈ s 0, μ 0 l * Real.exp (θ * g l)) * Real.exp (m * (θ ^ 2 * V)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by rw [Real.exp_add, mul_assoc]
      _ ≤ Real.exp (θ * ∑ l ∈ s 0, μ 0 l * g l + θ ^ 2 * V) * Real.exp (m * (θ ^ 2 * V)) :=
          mul_le_mul_of_nonneg_right hone (Real.exp_nonneg _)
      _ = _ := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Lemma 5.9.** If `|n - n'|₁ ≥ ρ` for all `n ∈ E` and `n' ∈ E'`, then one of the two sets has
probability at most `e^{-θρ/2 + mθ²V}`, for every `θ ≥ 0` with `2Dθ ≤ 1`. -/
theorem separated_le {D V θ ρ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ * (2 * D) ≤ 1) {m : ℕ}
    {s : Fin m → Finset ℤ} {μ : Fin m → ℤ → ℝ} (h0 : ∀ i, ∀ l ∈ s i, 0 ≤ μ i l)
    (h1 : ∀ i, ∑ l ∈ s i, μ i l = 1) (hD : ∀ i, ∀ l ∈ s i, |(l : ℝ)| ≤ D)
    (hV : ∀ i, ∑ l ∈ s i, μ i l * (l : ℝ) ^ 2 ≤ V) {E E' : Finset (Fin m → ℤ)}
    (hE : E ⊆ Fintype.piFinset s) (hE' : E' ⊆ Fintype.piFinset s)
    (hsep : ∀ n ∈ E, ∀ n' ∈ E', ρ ≤ l1 (n - n')) :
    ∑ n ∈ E, pw μ n ≤ Real.exp (-(θ * ρ / 2) + m * (θ ^ 2 * V)) ∨
      ∑ n ∈ E', pw μ n ≤ Real.exp (-(θ * ρ / 2) + m * (θ ^ 2 * V)) := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · left; simp [Real.exp_nonneg]
  set f : (Fin m → ℤ) → ℝ := fun n => E.inf' hne fun k => (l1 (n - k) : ℝ) with hfdef
  have htri (a b c : Fin m → ℤ) : (l1 (a - c) : ℝ) ≤ l1 (a - b) + l1 (b - c) := by
    simp only [l1_cast, ← Finset.sum_add_distrib, Pi.sub_apply, Int.cast_sub]
    exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _
  have hle (n n' : Fin m → ℤ) : f n ≤ f n' + l1 (n - n') := by
    obtain ⟨k, hk, hkeq⟩ := E.exists_mem_eq_inf' hne fun k => (l1 (n' - k) : ℝ)
    have h2 : f n ≤ l1 (n - k) := Finset.inf'_le _ hk
    have h3 : f n' = l1 (n' - k) := hkeq
    linarith [htri n n' k]
  have hsymm (n n' : Fin m → ℤ) : (l1 (n - n') : ℝ) = l1 (n' - n) := by
    simp only [l1_cast, Pi.sub_apply, Int.cast_sub]
    exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
  have hlip (n n' : Fin m → ℤ) : |f n - f n'| ≤ l1 (n - n') :=
    abs_le.mpr ⟨by linarith [hle n' n, hsymm n n'], by linarith [hle n n']⟩
  have hzero (n) (hn : n ∈ E) : f n ≤ 0 := by
    refine (Finset.inf'_le _ hn).trans (le_of_eq ?_)
    simp [l1]
  have hbig (n) (hn : n ∈ E') : ρ ≤ f n := Finset.le_inf' _ _ fun k hk => by
    rw [hsymm]; exact hsep k hk n hn
  set M := ∑ n ∈ Fintype.piFinset s, pw μ n * f n
  have hp {n} (hn : n ∈ Fintype.piFinset s) : 0 ≤ pw μ n := pw_nonneg h0 hn
  -- Markov's inequality for `e^{t (f - M)}` with `t = ± θ`.
  have markov {t : ℝ} (ht : |t| = θ) {A : Finset (Fin m → ℤ)} (hA : A ⊆ Fintype.piFinset s)
      (hAt : ∀ n ∈ A, θ * ρ / 2 ≤ t * f n - t * M) :
      ∑ n ∈ A, pw μ n ≤ Real.exp (-(θ * ρ / 2) + m * (θ ^ 2 * V)) := by
    have h2 := sum_pw_exp_le (θ := t) (D := D) (V := V) (by rwa [ht]) h0 h1 hD hV hlip
    have h3 : (∑ n ∈ A, pw μ n) * Real.exp (θ * ρ / 2 + t * M) ≤
        Real.exp (t * M + m * (t ^ 2 * V)) := by
      refine le_trans ?_ h2
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun n hn => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hA fun n hn _ =>
          mul_nonneg (hp hn) (Real.exp_nonneg _))
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hAt n hn])) (hp (hA hn))
    rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h3
    refine h3.trans (le_of_eq ?_)
    rw [← sq_abs t, ht]; congr 1; ring
  rcases le_or_gt (ρ / 2) M with h | h
  · left
    refine markov (t := -θ) (by rw [abs_neg, abs_of_nonneg hθ0]) hE fun n hn => ?_
    nlinarith [mul_le_mul_of_nonneg_left h hθ0, mul_le_mul_of_nonneg_left (hzero n hn) hθ0]
  · right
    refine markov (t := θ) (abs_of_nonneg hθ0) hE' fun n hn => ?_
    nlinarith [mul_le_mul_of_nonneg_left h.le hθ0, mul_le_mul_of_nonneg_left (hbig n hn) hθ0]

/-! ### Removing one part of a partition -/

/-- If of any two complementary groups of the nonnegative numbers `p w` one has sum at most `η`, then
all but one of the numbers have sum at most `3η`. -/
theorem exists_erase_sum_le {ι : Type*} [DecidableEq ι] [Nonempty ι] (W : Finset ι) (p : ι → ℝ)
    (hp : ∀ w ∈ W, 0 ≤ p w) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ A ⊆ W, ∑ w ∈ A, p w ≤ η ∨ ∑ w ∈ W \ A, p w ≤ η) :
    ∃ w₀, ∑ w ∈ W.erase w₀, p w ≤ 3 * η := by
  by_cases hbig : ∃ w ∈ W, η < p w
  · obtain ⟨w₀, hw₀, hlt⟩ := hbig
    refine ⟨w₀, ?_⟩
    rcases h {w₀} (by simpa using hw₀) with h | h
    · rw [Finset.sum_singleton] at h; linarith
    · rw [Finset.sdiff_singleton_eq_erase] at h; linarith
  push Not at hbig
  have hall : ∑ w ∈ W, p w ≤ 3 * η := by
    by_contra! hlt
    -- A group of numbers with sum in `(η, 2η]`.
    have key : ∀ S ⊆ W, η < ∑ w ∈ S, p w → ∃ A ⊆ S, η < ∑ w ∈ A, p w ∧ ∑ w ∈ A, p w ≤ 2 * η := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _ h; simp only [Finset.sum_empty] at h; linarith
      | insert a S ha ih =>
        intro hS hsum
        by_cases h2 : η < ∑ w ∈ S, p w
        · obtain ⟨A, hA, h3⟩ := ih ((Finset.subset_insert a S).trans hS) h2
          exact ⟨A, hA.trans (Finset.subset_insert a S), h3⟩
        · refine ⟨_, Finset.Subset.refl _, hsum, ?_⟩
          rw [Finset.sum_insert ha]
          linarith [hbig a (hS (Finset.mem_insert_self a S))]
    obtain ⟨A, hA, h1, h2⟩ := key W (Finset.Subset.refl W) (by linarith)
    have h3 := Finset.sum_sdiff (f := p) hA
    rcases h A hA with h | h <;> linarith
  obtain ⟨w₀⟩ := ‹Nonempty ι›
  exact ⟨w₀, (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    fun w hw _ => hp w hw).trans hall⟩

end Paper1
