module

public import Paper1WeightedSigns.DyadicKernels
public import Paper1WeightedSigns.SignTilts
import Mathlib.Tactic

/-!
# The key estimate for product densities (Section 4.2, Lemmas 4.2 and 4.3)

The torus is replaced by the grid `(Fin N)^ι`, whose point `x` stands for `(x_i / N)_i`. A density
`ρ_i` on the circle becomes the mass function `P_i = ρ_i / N`, so that `pair f P` is the integral
`Z` of `f ∏ ρ_i`, and `pair f (update P i (Pi.single v 1))` is the value `f_i(v / N)` of the
manuscript's one-variable polynomial `f_i`.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- `f` is the restriction to the grid of the trigonometric polynomial `∑_{n ∈ T} c_n e(n · x)`, all
of whose frequencies satisfy `|n|₁ ≤ d`. -/
structure GridTrig (d : ℕ) (T : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (f : (ι → Fin N) → ℝ) :
    Prop where
  degree : ∀ n ∈ T, ∑ i, (n i).natAbs ≤ d
  expansion : ∀ x, (f x : ℂ) = ∑ n ∈ T, c n * ∏ i, ec (n i * ((x i : ℕ) / N : ℝ))

variable [DecidableEq ι] {d a : ℕ} {T : Finset (ι → ℤ)} {c : (ι → ℤ) → ℂ} {f : (ι → Fin N) → ℝ}

/-- Integration of a character against a product density factorizes. -/
theorem GridTrig.pair_eq (h : GridTrig d T c f) (φ : ι → Fin N → ℝ) :
    (pair f φ : ℂ) =
      ∑ n ∈ T, c n * ∏ i, ∑ u : Fin N, ec (n i * ((u : ℕ) / N : ℝ)) * (φ i u : ℂ) := by
  rw [pair]
  push_cast
  simp only [h.expansion, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]; ring

omit [DecidableEq ι] in
theorem natAbs_le_degree (h : GridTrig d T c f) {n : ι → ℤ} (hn : n ∈ T) (i : ι) :
    (n i).natAbs ≤ d :=
  (single_le_sum (f := fun i => (n i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (h.degree n hn)

/-- **Weighted degree** (proof of Lemma 4.2): a product of increments `g_{2^{j_i}}`, `i ∈ I`, is
orthogonal to `f` unless `∑_{i ∈ I} 2^{j_i} ≤ 2d`. -/
theorem GridTrig.weight_le (h : GridTrig d T c f) (hN : 8 * 2 ^ a ≤ N) (I : Finset ι)
    (j : ι → Fin (a + 1)) (φ : ι → Fin N → ℝ)
    (hφ : ∀ i ∈ I, ∃ r y : ℝ, φ i = fun u : Fin N => r * gker (j i) ((u : ℕ) / N - y))
    (hne : pair f φ ≠ 0) : ∑ i ∈ I, (2 : ℝ) ^ (j i : ℕ) ≤ 2 * d := by
  have h1 : (pair f φ : ℂ) ≠ 0 := by exact_mod_cast hne
  rw [h.pair_eq] at h1
  obtain ⟨n, hn, hn0⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h2 := prod_ne_zero_iff.mp (right_ne_zero_of_mul hn0)
  have h3 : ∀ i ∈ I, 2 ^ (j i : ℕ) ≤ 2 * (n i).natAbs := by
    intro i hi
    by_contra hlt
    refine h2 i (mem_univ i) ?_
    obtain ⟨r, y, hr⟩ := hφ i hi
    have hj : 2 ^ (j i : ℕ) ≤ 2 ^ a := Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.mp (j i).isLt)
    have h4 := sum_ec_mul_gker (N := N) (j := j i) (k := n i) (by
      rw [Int.abs_eq_natAbs]; exact_mod_cast not_le.mp hlt) (by omega) y
    calc _ = (r : ℂ) * ∑ u : Fin N, ec (n i * ((u : ℕ) / N : ℝ)) *
          (gker (j i) ((u : ℕ) / N - y) : ℂ) := by
          rw [hr, mul_sum]
          exact sum_congr rfl fun u _ => by push_cast; ring
      _ = 0 := by rw [h4, mul_zero]
  have h5 : ∑ i ∈ I, 2 ^ (j i : ℕ) ≤ 2 * d := calc
    _ ≤ ∑ i ∈ I, 2 * (n i).natAbs := sum_le_sum h3
    _ ≤ ∑ i, 2 * (n i).natAbs := sum_le_sum_of_subset (subset_univ I)
    _ ≤ 2 * d := by rw [← mul_sum]; exact Nat.mul_le_mul_left 2 (h.degree n hn)
  exact_mod_cast h5

/-- **Reproducing property** (proof of Lemma 4.3): `∫ f_i(x) K_J(x - v) dx = f_i(v)`. -/
theorem GridTrig.reproduce (h : GridTrig d T c f) (hN : 8 * 2 ^ a ≤ N) (hd : d ≤ 2 ^ a)
    (φ : ι → Fin N → ℝ) (i : ι) (v : Fin N) :
    pair f (Function.update φ i fun u => dyK (2 ^ a) ((u : ℕ) / N - (v : ℕ) / N) / N) =
      pair f (Function.update φ i (Pi.single v 1)) := by
  have hN0 : (N : ℂ) ≠ 0 := by
    have : 0 < 2 ^ a := by positivity
    exact_mod_cast (by omega : N ≠ 0)
  have key : (pair f (Function.update φ i fun u =>
      dyK (2 ^ a) ((u : ℕ) / N - (v : ℕ) / N) / N) : ℂ) =
      pair f (Function.update φ i (Pi.single v 1)) := by
    rw [h.pair_eq, h.pair_eq]
    refine sum_congr rfl fun n hn => ?_
    congr 1
    refine prod_congr rfl fun l _ => ?_
    rcases eq_or_ne l i with rfl | hl
    · have h1 := sum_ec_mul_dyK (n := 2 ^ a) (by positivity) (k := n l) (by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast (natAbs_le_degree h hn l).trans hd) hN ((v : ℕ) / N)
      have h2 : ∑ u : Fin N, ec (n l * ((u : ℕ) / N : ℝ)) * ((Pi.single v 1 : Fin N → ℝ) u : ℂ) =
          ec (n l * ((v : ℕ) / N : ℝ)) := by
        rw [sum_eq_single v (fun u _ hu => by simp [hu]) (by simp)]
        simp
      have h3 : ∑ u : Fin N, ec (n l * ((u : ℕ) / N : ℝ)) *
          ((dyK (2 ^ a) ((u : ℕ) / N - (v : ℕ) / N) / N : ℝ) : ℂ) =
          (∑ u : Fin N, ec (n l * ((u : ℕ) / N : ℝ)) *
            (dyK (2 ^ a) ((u : ℕ) / N - (v : ℕ) / N) : ℂ)) / N := by
        rw [sum_div]
        exact sum_congr rfl fun u _ => by push_cast; ring
      simp only [Function.update_self]
      rw [h2, h3, h1]
      field_simp
    · simp only [Function.update_of_ne hl]
  exact_mod_cast key

theorem pair_update_eq_sum (f : (ι → Fin N) → ℝ) (P : ι → Fin N → ℝ) (i : ι) (ψ : Fin N → ℝ) :
    pair f (Function.update P i ψ) =
      ∑ v, ψ v * pair f (Function.update P i (Pi.single v 1)) := by
  simp only [← pair_update_smul]
  rw [← pair_update_sum]
  congr 2
  funext u
  simp [Pi.single_apply]

/-- **Lemma 4.2** with `C₂² = 44316000`: for shifts `y_i` and coefficients `|α_{ij}| ≤ 1`,
`|∑_{i,j} j α_{ij} ∫ f_i(x) g_j(x - y_i) dx| ≤ C₂ √(d L Z ∑_i max f_i)`, with `L = a + 1` scales. -/
theorem tilt_bound (h : GridTrig d T c f) (hf : ∀ x, 0 ≤ f x) (hN : 8 * 2 ^ a ≤ N)
    (hd : 2 ^ a ≤ 2 * d) {P : ι → Fin N → ℝ} (hP : ∀ i u, 1 / 2 / N ≤ P i u)
    {α : ι → Fin (a + 1) → ℝ} (hα : ∀ i j, |α i j| ≤ 1) (y : ι → ℝ) {M : ι → ℝ}
    (hM : ∀ i v, pair f (Function.update P i (Pi.single v 1)) ≤ M i) :
    (∑ i, ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * (α i j *
      pair f (Function.update P i fun u => gker j ((u : ℕ) / N - y i) / N))) ^ 2 ≤
        44316000 * (d * (a + 1)) * pair f P * ∑ i, M i := by
  have hN0 : 0 < N := by have : 0 < 2 ^ a := by positivity
                         omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hP0 (i u) : 0 ≤ P i u := le_trans (by positivity) (hP i u)
  have hM0 (i) : 0 ≤ M i := (pair_update_single_nonneg hf hP0 i _).trans (hM i ⟨0, hN0⟩)
  let G : ι → Fin (a + 1) → Fin N → ℝ := fun i j u =>
    1 / 100 * α i j / N * gker j ((u : ℕ) / N - y i)
  have hG (i j u) : |G i j u| ≤ 1 / 100 * (|gker j ((u : ℕ) / N - y i)| / N) := by
    simp only [G]
    rw [abs_mul, abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
    calc _ = |α i j| * (1 / 100 * (|gker j ((u : ℕ) / N - y i)| / N)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (hα i j)
  have hGP (i u) : ∑ j, |G i j u| ≤ P i u := by
    refine le_trans ?_ (hP i u)
    refine (sum_le_sum fun j _ => hG i j u).trans ?_
    rw [← mul_sum, ← sum_div, Fin.sum_univ_eq_sum_range (fun j => |gker j ((u : ℕ) / N - y i)|)]
    have := sum_abs_gker_le a ((u : ℕ) / N - y i)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hNr.le
  have hrand := randomization hf hGP (Δ := 2 * d) (by positivity) fun I j φ hφ hne =>
    h.weight_le hN I j φ (fun i hi => ⟨_, _, hφ i hi⟩) hne
  have hZ : 0 ≤ pair f P := pair_nonneg hf hP0
  -- the first moments
  have hmom (i) (j : Fin (a + 1)) :
      2 ^ (j : ℕ) * pair f (Function.update P i fun u => |G i j u|) ≤ 18 / 100 * M i := by
    have hj : 2 ^ (j : ℕ) ≤ 2 ^ a := Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.mp j.isLt)
    have hg := sum_abs_gker_grid (N := N) (j := j) (by omega) (y i)
    have h1 : pair f (Function.update P i fun u => |G i j u|) ≤
        ∑ u : Fin N, 1 / 100 * (|gker j ((u : ℕ) / N - y i)| / N) * M i := by
      refine (pair_update_mono hf hP0 i (hG i j)).trans ?_
      rw [pair_update_eq_sum]
      exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hM i v) (by positivity)
    rw [← sum_mul, ← mul_sum, ← sum_div] at h1
    have h2 : 2 ^ (j : ℕ) * ((∑ u : Fin N, |gker j ((u : ℕ) / N - y i)|) / N) ≤ 18 := by
      rw [← mul_div_assoc, div_le_iff₀ hNr]; exact hg
    calc _ ≤ 2 ^ (j : ℕ) * (1 / 100 * ((∑ u : Fin N, |gker j ((u : ℕ) / N - y i)|) / N) * M i) := by
          gcongr
      _ = 1 / 100 * (2 ^ (j : ℕ) * ((∑ u : Fin N, |gker j ((u : ℕ) / N - y i)|) / N)) * M i := by
          ring
      _ ≤ 1 / 100 * 18 * M i := by have := hM0 i; gcongr
      _ = _ := by ring
  have hsum : ∑ i, ∑ j : Fin (a + 1), 2 ^ (j : ℕ) *
      pair f (Function.update P i fun u => |G i j u|) ≤ 18 / 100 * (a + 1) * ∑ i, M i := by
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hmom i j).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, ← mul_sum]; push_cast; ring
  have hleft : ∑ i, ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * pair f (Function.update P i (G i j)) =
      1 / 100 * ∑ i, ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * (α i j *
        pair f (Function.update P i fun u => gker j ((u : ℕ) / N - y i) / N)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : G i j = fun u : Fin N => (1 / 100 * α i j) * (gker j ((u : ℕ) / N - y i) / N) := by
      funext u; simp only [G]; ring
    rw [this, pair_update_smul]; ring
  rw [hleft] at hrand
  have hJ : (2 : ℝ) ^ a ≤ 2 * d := by exact_mod_cast hd
  have hcoef : 4102 * (2 * (d : ℝ)) + 8208 * 2 ^ a ≤ 24620 * d := by linarith
  have hMs : 0 ≤ ∑ i, M i := sum_nonneg fun i _ => hM0 i
  have h1 := hrand.trans (mul_le_mul (mul_le_mul_of_nonneg_right hcoef hZ) hsum
    (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (by positivity)
      (pair_update_nonneg hf hP0 i fun u => abs_nonneg _)) (by positivity))
  rw [mul_pow] at h1
  linarith

/-- **Lemma 4.3** with `C₃² = 44316000 · 44316004`: if `d L ≤ m` and there are at most `m`
coordinates, then `|∑_{i,j} j α_{ij} ∫ f_i(x) g_j(x - y_i) dx| ≤ C₃ Z √(m d L)`. -/
theorem tilt_bound_bootstrap (h : GridTrig d T c f) (hf : ∀ x, 0 ≤ f x) (hN : 8 * 2 ^ a ≤ N)
    (hd : 2 ^ a ≤ 2 * d) (hd' : d ≤ 2 ^ a) {m : ℝ} (hcard : (Fintype.card ι : ℝ) ≤ m)
    (hm : (d : ℝ) * (a + 1) ≤ m) {P : ι → Fin N → ℝ} (hP : ∀ i u, 1 / 2 / N ≤ P i u)
    {α : ι → Fin (a + 1) → ℝ} (hα : ∀ i j, |α i j| ≤ 1) (y : ι → ℝ) :
    (∑ i, ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * (α i j *
      pair f (Function.update P i fun u => gker j ((u : ℕ) / N - y i) / N))) ^ 2 ≤
        44316000 * 44316004 * (m * (d * (a + 1))) * pair f P ^ 2 := by
  have hN0 : 0 < N := by have : 0 < 2 ^ a := by positivity
                         omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hP0 (i u) : 0 ≤ P i u := le_trans (by positivity) (hP i u)
  have hZ : 0 ≤ pair f P := pair_nonneg hf hP0
  have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
  choose v hv using fun i => Finite.exists_max fun v : Fin N =>
    pair f (Function.update P i (Pi.single v 1))
  set M : ι → ℝ := fun i => pair f (Function.update P i (Pi.single (v i) 1)) with hMdef
  have hM0 (i) : 0 ≤ M i := pair_update_single_nonneg hf hP0 i _
  have hMs : 0 ≤ ∑ i, M i := sum_nonneg fun i _ => hM0 i
  -- the maximum of `f_i` is its mean plus a sum of tilts
  have hrep (i) : M i ≤ 2 * pair f P + ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * ((1 : ℝ) *
      pair f (Function.update P i fun u => gker j ((u : ℕ) / N - (v i : ℕ) / N) / N)) := by
    have h1 : M i = pair f (Function.update P i fun u => ∑ o : Option (Fin (a + 1)),
        o.elim (1 / N : ℝ) fun j => 2 ^ (j : ℕ) * (gker j ((u : ℕ) / N - (v i : ℕ) / N) / N)) := by
      rw [hMdef]
      simp only
      rw [← h.reproduce hN hd' P i (v i)]
      congr 2
      funext u
      have h2 := sum_mul_gker a ((u : ℕ) / N - (v i : ℕ) / N)
      rw [← Fin.sum_univ_eq_sum_range
        (fun j => 2 ^ j * gker j ((u : ℕ) / N - (v i : ℕ) / N))] at h2
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, ← mul_div_assoc, ← sum_div]
      rw [h2]; ring
    rw [h1, pair_update_sum, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, pair_update_smul]
    refine add_le_add_left ?_ _
    have h3 := pair_update_mono hf hP0 i (ψ := fun _ => 1 / N) (ψ' := fun u => 2 * P i u)
      fun u => by
        have := hP i u
        rw [div_div] at this
        calc (1 : ℝ) / N = 2 * (1 / (2 * N)) := by field_simp
          _ ≤ _ := by linarith
    rwa [pair_update_smul, Function.update_eq_self] at h3
  have hT := tilt_bound h hf hN hd hP (α := fun _ _ => 1) (fun _ _ => by simp)
    (fun i => (v i : ℕ) / N) hv
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hrep i
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  change ∑ i, M i ≤ _ at hsum
  have hT' := tilt_bound h hf hN hd hP hα y hv
  change _ ≤ _ * ∑ i, M i at hT hT'
  generalize ∑ i, ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * ((1 : ℝ) *
      pair f (Function.update P i fun u => gker j ((u : ℕ) / N - (v i : ℕ) / N) / N)) = X
      at hsum hT
  generalize ∑ i, M i = R at *
  generalize pair f P = Z at *
  have hdL : (0 : ℝ) ≤ d * (a + 1) := by positivity
  have hm0 : 0 ≤ m := hdL.trans hm
  have hmZ : 0 ≤ m * Z := mul_nonneg hm0 hZ
  -- the bootstrap `R ≤ (4 + C₂²) m Z`
  have hR : R ≤ 44316004 * (m * Z) := by
    have h1 : R ≤ 2 * (m * Z) + X := by
      have : (Fintype.card ι : ℝ) * (2 * Z) ≤ m * (2 * Z) := by gcongr
      linarith
    have h2 : X ^ 2 ≤ 44316000 * (m * Z) * R := by
      refine hT.trans ?_
      have : (d : ℝ) * (a + 1) * Z ≤ m * Z := by gcongr
      calc _ = 44316000 * ((d : ℝ) * (a + 1) * Z) * R := by ring
        _ ≤ _ := by gcongr
    by_contra hlt
    push Not at hlt
    have h3 : 0 < R := lt_of_le_of_lt (by positivity) hlt
    have h4 : (R - 2 * (m * Z)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [mul_pos h3 (sub_pos.mpr hlt), sq_nonneg (m * Z)]
  calc _ ≤ _ := hT'
    _ ≤ 44316000 * (d * (a + 1)) * Z * (44316004 * (m * Z)) := by gcongr
    _ = _ := by ring

end Paper1Signs
