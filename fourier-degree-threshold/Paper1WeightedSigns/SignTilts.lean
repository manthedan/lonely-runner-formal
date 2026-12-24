module

public import Paper1WeightedSigns.SignInequality
import Mathlib.Tactic

/-!
# Random signs behind product densities (Section 4.2, the proof of Lemma 4.2)

`pair f φ = ∑_x f(x) ∏_i φ_i(x_i)` for a function `f` on `X^ι`, `X` finite. In the application `X`
is a grid on the circle.

`randomization` is the randomization step of Lemma 4.2. Each coordinate `i` receives a type
`τ i`, either `none` or a scale `j`, and a fair sign. For fixed types `f` becomes a nonnegative
function of the signs, and `sign_tilt` applies Theorem 1.2 to it.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open Finset
open scoped BigOperators

/-! ### Theorem 1.2 for signs with types -/

/-- The weight `2^j` of the type `j`, and `0` for a coordinate without type. -/
def wt {a : ℕ} (o : Option (Fin (a + 1))) : ℝ := o.elim 0 fun j => 2 ^ (j : ℕ)

@[simp] theorem wt_none {a : ℕ} : wt (none : Option (Fin (a + 1))) = 0 := rfl

@[simp] theorem wt_some {a : ℕ} (j : Fin (a + 1)) : wt (some j) = 2 ^ (j : ℕ) := rfl

theorem wt_nonneg {a : ℕ} (o : Option (Fin (a + 1))) : 0 ≤ wt o := by
  cases o <;> simp

theorem chi_singleton {κ : Type*} (b : κ) (σ : κ → ℤˣ) : chi {b} σ = sgn b σ := by simp [chi]

/-- The mean and the first order coefficients of a function on the cube. -/
theorem sum_expansion {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Finset κ → ℝ) (K : Finset κ) :
    ∑ σ : κ → ℤˣ, (∑ I, c I * chi I σ) * chi K σ = Fintype.card (κ → ℤˣ) * c K := by
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, sum_chi_mul_chi, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

/-- **Theorem 1.2 with Cauchy-Schwarz**: a nonnegative function `F = ∑_I c_I χ_I` of signs `σ_i` of
weight `wt (τ i)`, of weighted degree at most `Δ`, has first order coefficients with
`(∑_i wt_i c_{i})² ≤ (4102 Δ + 8208 J) (∑_i wt_i) c_∅²`. -/
theorem sign_tilt {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℕ} (τ : ι → Option (Fin (a + 1)))
    {c : Finset ι → ℝ} {Δ : ℝ}
    (hc : ∀ I, c I ≠ 0 → (∀ i ∈ I, τ i ≠ none) ∧ ∑ i ∈ I, wt (τ i) ≤ Δ)
    (hnn : ∀ σ : ι → ℤˣ, 0 ≤ ∑ I, c I * chi I σ) :
    (∑ i, wt (τ i) * c {i}) ^ 2 ≤
      (4102 * Δ + 8208 * 2 ^ a) * (∑ i, wt (τ i)) * c ∅ ^ 2 := by
  classical
  -- group the coordinates by type
  let n : Fin (a + 1) → ℕ := fun j => Fintype.card {i // τ i = some j}
  let e (j : Fin (a + 1)) : Fin (n j) ≃ {i // τ i = some j} := (Fintype.equivFin _).symm
  have hτ (b : Σ j, Fin (n j)) : τ (e b.1 b.2).1 = some b.1 := (e b.1 b.2).2
  have hinj : Function.Injective fun b : Σ j, Fin (n j) => (e b.1 b.2).1 := by
    rintro ⟨j, x⟩ ⟨j', x'⟩ h
    have h1 := hτ ⟨j, x⟩
    have h2 := hτ ⟨j', x'⟩
    simp only at h h1 h2
    rw [h, h2] at h1
    obtain rfl : j' = j := Option.some_injective _ h1
    congr 1
    exact (e j').injective (Subtype.ext h)
  let emb : (Σ j, Fin (n j)) ↪ ι := ⟨fun b => (e b.1 b.2).1, hinj⟩
  have hemb (b) : τ (emb b) = some b.1 := hτ b
  have hrange (i : ι) (hi : τ i ≠ none) : i ∈ Set.range emb := by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hi
    exact ⟨⟨j, (e j).symm ⟨i, hj⟩⟩, by simp [emb]⟩
  have hsum (g : ι → ℝ) : ∑ i, wt (τ i) * g i = ∑ b, 2 ^ (b.1 : ℕ) * g (emb b) :=
    (Fintype.sum_of_injective emb emb.injective _ _ (fun i hi => by
      have : τ i = none := by by_contra h; exact hi (hrange i h)
      simp [this]) fun b => by rw [hemb, wt_some]).symm
  let F : ((Σ j, Fin (n j)) → ℤˣ) → ℝ := fun σ => ∑ I, c (I.map emb) * chi I σ
  have hF0 (σ) : 0 ≤ F σ := by
    have h := hnn (Function.extend emb σ 1)
    refine h.trans_eq (Fintype.sum_of_injective (Finset.map emb) (Finset.map_injective emb) _ _
      (fun I hI => ?_) fun I => ?_).symm
    · have : c I = 0 := by
        by_contra h0
        refine hI ⟨I.preimage emb emb.injective.injOn, ?_⟩
        ext i
        simp only [Finset.mem_map, mem_preimage]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact hb
        · intro hi
          obtain ⟨b, rfl⟩ := hrange i ((hc I h0).1 i hi)
          exact ⟨b, hi, rfl⟩
      rw [this, zero_mul]
    · congr 1
      rw [chi, chi, Finset.prod_map]
      exact Finset.prod_congr rfl fun b _ => by simp [sgn, emb.injective.extend_apply]
  have hdeg : WeightedDegLE n (fun j => 2 ^ (j : ℕ)) Δ F := by
    refine ⟨fun I => c (I.map emb), fun I hI => ?_, fun σ => rfl⟩
    refine le_of_eq_of_le ?_ (hc _ hI).2
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun b _ => by rw [hemb, wt_some]
  set E : ℝ := (Fintype.card ((Σ j, Fin (n j)) → ℤˣ) : ℝ) with hE
  have hE0 : 0 < E := by rw [hE]; exact_mod_cast Fintype.card_pos
  have h0 : ∑ σ, F σ = E * c ∅ := by
    have := sum_expansion (fun I : Finset (Σ j, Fin (n j)) => c (I.map emb)) ∅
    simpa only [chi_empty, mul_one, map_empty] using this
  have h1 : ∑ σ, F σ * ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ = E * ∑ i, wt (τ i) * c {i} := by
    have hS (σ : (Σ j, Fin (n j)) → ℤˣ) : ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ =
        ∑ b : Σ j, Fin (n j), 2 ^ (b.1 : ℕ) * chi {b} σ := by
      rw [Fintype.sum_sigma]
      simp only [S, mul_sum, chi_singleton]
    rw [hsum]
    simp only [hS, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have := sum_expansion (fun I : Finset (Σ j, Fin (n j)) => c (I.map emb)) {b}
    rw [map_singleton] at this
    rw [mul_left_comm, ← this, mul_sum]
    exact sum_congr rfl fun σ _ => by ring
  have hH : ∑ i, wt (τ i) = ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * (n j : ℝ) := by
    have := hsum fun _ => 1
    simp only [mul_one] at this
    rw [this, Fintype.sum_sigma]
    simp [mul_comm]
  have hH0 : 0 ≤ ∑ i, wt (τ i) := sum_nonneg fun i _ => wt_nonneg _
  -- Cauchy-Schwarz over the scales
  have hCS (σ : (Σ j, Fin (n j)) → ℤˣ) : (∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ) ^ 2 ≤
      (∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ ^ 2 / n j) * ∑ i, wt (τ i) := by
    rw [hH]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => by positivity)
      (fun j _ => by positivity) fun j _ => le_of_eq ?_
    rcases Nat.eq_zero_or_pos (n j) with h | h
    · have : S n j σ = 0 := by
        rw [S]
        have : IsEmpty (Fin (n j)) := by rw [h]; infer_instance
        exact Fintype.sum_empty _
      simp [this]
    · have : (n j : ℝ) ≠ 0 := by positivity
      field_simp
  have hW := weighted_sign_inequality_explicit a n hdeg hF0
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (by simp)] at hW
  -- Cauchy-Schwarz with respect to the weight `F`
  have h2 : (∑ σ, F σ * ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ) ^ 2 ≤
      (∑ σ, F σ) * ((∑ i, wt (τ i)) * ((4102 * Δ + 8208 * 2 ^ a) * ∑ σ, F σ)) := by
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := F)
      (g := fun σ => F σ * (∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ) ^ 2) (fun σ _ => hF0 σ)
      (fun σ _ => mul_nonneg (hF0 σ) (sq_nonneg _)) fun σ _ => le_of_eq (by ring)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun σ _ => hF0 σ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hW hH0)
    rw [mul_sum]
    refine sum_le_sum fun σ _ => ?_
    calc _ ≤ F σ * ((∑ j : Fin (a + 1), 2 ^ (j : ℕ) * S n j σ ^ 2 / n j) * ∑ i, wt (τ i)) :=
          mul_le_mul_of_nonneg_left (hCS σ) (hF0 σ)
      _ = _ := by ring
  rw [h1, h0] at h2
  have h3 : E ^ 2 * (∑ i, wt (τ i) * c {i}) ^ 2 ≤
      E ^ 2 * ((4102 * Δ + 8208 * 2 ^ a) * (∑ i, wt (τ i)) * c ∅ ^ 2) := by linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/-! ### Integrals against product densities -/

section Pair

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]

/-- `∑_x f(x) ∏_i φ_i(x_i)`, the integral of `f` against a product density. -/
def pair (f : (ι → X) → ℝ) (φ : ι → X → ℝ) : ℝ := ∑ x, f x * ∏ i, φ i (x i)

theorem pair_nonneg {f : (ι → X) → ℝ} {φ : ι → X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hφ : ∀ i u, 0 ≤ φ i u) : 0 ≤ pair f φ :=
  sum_nonneg fun x _ => mul_nonneg (hf x) (prod_nonneg fun i _ => hφ i _)

omit [Fintype X] in
theorem prod_update (φ : ι → X → ℝ) (i : ι) (ψ : X → ℝ) (x : ι → X) :
    ∏ l, Function.update φ i ψ l (x l) = ψ (x i) * ∏ l ∈ univ.erase i, φ l (x l) := by
  rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]

theorem pair_update (f : (ι → X) → ℝ) (φ : ι → X → ℝ) (i : ι) (ψ : X → ℝ) :
    pair f (Function.update φ i ψ) =
      ∑ x, f x * (ψ (x i) * ∏ l ∈ univ.erase i, φ l (x l)) := by
  simp only [pair, prod_update]

theorem pair_update_sum {O : Type*} (s : Finset O) (f : (ι → X) → ℝ) (φ : ι → X → ℝ) (i : ι)
    (ψ : O → X → ℝ) : pair f (Function.update φ i fun u => ∑ o ∈ s, ψ o u) =
      ∑ o ∈ s, pair f (Function.update φ i (ψ o)) := by
  simp only [pair_update, sum_mul, mul_sum]
  exact sum_comm

theorem pair_update_smul (f : (ι → X) → ℝ) (φ : ι → X → ℝ) (i : ι) (c : ℝ) (ψ : X → ℝ) :
    pair f (Function.update φ i fun u => c * ψ u) = c * pair f (Function.update φ i ψ) := by
  simp only [pair_update, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem pair_update_mono {f : (ι → X) → ℝ} {φ : ι → X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hφ : ∀ i u, 0 ≤ φ i u) (i : ι) {ψ ψ' : X → ℝ} (h : ∀ u, ψ u ≤ ψ' u) :
    pair f (Function.update φ i ψ) ≤ pair f (Function.update φ i ψ') := by
  simp only [pair_update]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _)
    (prod_nonneg fun l _ => hφ l _)) (hf x)

theorem pair_update_nonneg {f : (ι → X) → ℝ} {φ : ι → X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hφ : ∀ i u, 0 ≤ φ i u) (i : ι) {ψ : X → ℝ} (h : ∀ u, 0 ≤ ψ u) :
    0 ≤ pair f (Function.update φ i ψ) := by
  refine pair_nonneg hf fun l u => ?_
  rcases eq_or_ne l i with rfl | hl
  · rw [Function.update_self]; exact h u
  · rw [Function.update_of_ne hl]; exact hφ l u

theorem pair_update_single_nonneg [DecidableEq X] {f : (ι → X) → ℝ} {φ : ι → X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hφ : ∀ i u, 0 ≤ φ i u) (i : ι) (v : X) :
    0 ≤ pair f (Function.update φ i (Pi.single v 1)) :=
  pair_update_nonneg hf hφ i fun u => by rw [Pi.single_apply]; split_ifs <;> norm_num

/-- Expanding a product of sums over the types. -/
theorem sum_pair {O : Type*} [Fintype O] (f : (ι → X) → ℝ) (H : ι → O → X → ℝ) :
    ∑ τ : ι → O, pair f (fun i => H i (τ i)) = pair f fun i u => ∑ o, H i o u := by
  classical
  simp only [pair]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, prod_univ_sum, Fintype.piFinset_univ]

/-- Expanding a product of functions `w_i + σ_i v_i` that are affine in the signs. -/
theorem pair_signs (f : (ι → X) → ℝ) (w v : ι → X → ℝ) (σ : ι → ℤˣ) :
    pair f (fun i u => w i u + sgn i σ * v i u) =
      ∑ I, pair f (fun i => if i ∈ I then v i else w i) * chi I σ := by
  simp only [pair, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h1 : ∏ i, (w i (x i) + sgn i σ * v i (x i)) =
      ∏ i, (sgn i σ * v i (x i) + w i (x i)) := prod_congr rfl fun i _ => add_comm _ _
  rw [h1, Fintype.prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have h2 : ∏ i, (if i ∈ I then v i else w i) (x i) =
      (∏ i ∈ I, v i (x i)) * ∏ i ∈ Iᶜ, w i (x i) := by
    rw [← prod_mul_prod_compl I]
    congr 1
    · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
    · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_compl.mp hi)]
  rw [h2, prod_mul_distrib, chi]
  ring

/-- **The randomization step of Lemma 4.2.** `P_i ≥ ∑_j |G_{ij}|` are nonnegative weights, `f ≥ 0`,
and `hdeg` says that a product of increments `G_{ij}` of total weight more than `Δ` is orthogonal to
`f`. Then the sum of the tilts is controlled by the mass and by the first moments. -/
theorem randomization {a : ℕ} {f : (ι → X) → ℝ} (hf : ∀ x, 0 ≤ f x) {P : ι → X → ℝ}
    {G : ι → Fin (a + 1) → X → ℝ} (hGP : ∀ i u, ∑ j, |G i j u| ≤ P i u) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdeg : ∀ (I : Finset ι) (j : ι → Fin (a + 1)) (φ : ι → X → ℝ), (∀ i ∈ I, φ i = G i (j i)) →
      pair f φ ≠ 0 → ∑ i ∈ I, (2 : ℝ) ^ (j i : ℕ) ≤ Δ) :
    (∑ i, ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * pair f (Function.update P i (G i j))) ^ 2 ≤
      (4102 * Δ + 8208 * 2 ^ a) * pair f P * ∑ i, ∑ j : Fin (a + 1),
        2 ^ (j : ℕ) * pair f (Function.update P i fun u => |G i j u|) := by
  classical
  let w : ι → Option (Fin (a + 1)) → X → ℝ := fun i o u =>
    o.elim (P i u - ∑ j, |G i j u|) fun j => |G i j u|
  let v : ι → Option (Fin (a + 1)) → X → ℝ := fun i o u => o.elim 0 fun j => G i j u
  have hw0 (i o u) : |v i o u| ≤ w i o u := by
    cases o with
    | none => simpa [v, w] using hGP i u
    | some j => exact le_rfl
  have hwP (i u) : ∑ o, w i o u = P i u := by simp [w, Fintype.sum_option]
  let A : (ι → Option (Fin (a + 1))) → ℝ := fun τ => pair f fun i => w i (τ i)
  let B : (ι → Option (Fin (a + 1))) → ℝ := fun τ =>
    ∑ i, wt (τ i) * pair f (Function.update (fun l => w l (τ l)) i (v i (τ i)))
  have hC : 0 ≤ 4102 * Δ + 8208 * 2 ^ a := by positivity
  have hA0 (τ) : 0 ≤ A τ := pair_nonneg hf fun i u => (abs_nonneg _).trans (hw0 i _ u)
  -- the inequality for fixed types
  have hfix (τ) : B τ ^ 2 ≤
      ((4102 * Δ + 8208 * 2 ^ a) * A τ) * ((∑ i, wt (τ i)) * A τ) := by
    have h := sign_tilt τ (Δ := Δ)
      (c := fun I => pair f fun i => if i ∈ I then v i (τ i) else w i (τ i)) (fun I hI => ?_)
      fun σ => ?_
    · have h1 (i : ι) : (fun l => if l ∈ ({i} : Finset ι) then v l (τ l) else w l (τ l)) =
          Function.update (fun l => w l (τ l)) i (v i (τ i)) := by
        funext l
        rcases eq_or_ne l i with rfl | h
        · simp
        · simp [h]
      have h2 : (fun i => if i ∈ (∅ : Finset ι) then v i (τ i) else w i (τ i)) =
          fun i => w i (τ i) := by simp
      simp only [h1, h2] at h
      refine h.trans_eq ?_
      simp only [A]; ring
    · have hsome : ∀ i ∈ I, τ i ≠ none := by
        intro i hi hn
        refine hI (sum_eq_zero fun x _ => ?_)
        rw [prod_eq_zero (mem_univ i), mul_zero]
        simp [hi, hn, v]
      refine ⟨hsome, ?_⟩
      have h := hdeg I (fun i => (τ i).getD 0) _ (fun i hi => ?_) hI
      · refine le_of_eq_of_le (sum_congr rfl fun i hi => ?_) h
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (hsome i hi)
        simp [hj]
      · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (hsome i hi)
        simp [hi, hj, v]
    · rw [← pair_signs]
      refine pair_nonneg hf fun i u => ?_
      have h1 := hw0 i (τ i) u
      have h2 : |sgn i σ * v i (τ i) u| = |v i (τ i) u| := by rw [abs_mul, abs_sgn, one_mul]
      have h3 := neg_abs_le (sgn i σ * v i (τ i) u)
      linarith
  -- averaging over the types
  have hupd (i : ι) (ψ : Option (Fin (a + 1)) → X → ℝ) :
      ∑ τ : ι → Option (Fin (a + 1)), pair f (Function.update (fun l => w l (τ l)) i (ψ (τ i))) =
        pair f (Function.update P i fun u => ∑ o, ψ o u) := by
    have h := sum_pair f (Function.update w i ψ)
    have h1 (τ : ι → Option (Fin (a + 1))) : (fun l => Function.update w i ψ l (τ l)) =
        Function.update (fun l => w l (τ l)) i (ψ (τ i)) := by
      funext l
      rcases eq_or_ne l i with rfl | h
      · simp
      · simp [h]
    have h2 : (fun l u => ∑ o, Function.update w i ψ l o u) =
        Function.update P i fun u => ∑ o, ψ o u := by
      funext l
      rcases eq_or_ne l i with rfl | h
      · simp
      · simp [h, hwP]
    simpa only [h1, h2] using h
  have hA : ∑ τ, A τ = pair f P := by
    have h := sum_pair f w
    simpa only [hwP] using h
  have hB : ∑ τ, B τ =
      ∑ i, ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * pair f (Function.update P i (G i j)) := by
    simp only [B]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [← pair_update_smul]
    rw [hupd i fun o u => wt o * v i o u, pair_update_sum, Fintype.sum_option]
    simp [v, pair_update]
  have hH : ∑ τ, (∑ i, wt (τ i)) * A τ = ∑ i, ∑ j : Fin (a + 1),
      2 ^ (j : ℕ) * pair f (Function.update P i fun u => |G i j u|) := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have h (τ : ι → Option (Fin (a + 1))) : A τ =
        pair f (Function.update (fun l => w l (τ l)) i (w i (τ i))) := by
      simp only [A]; congr 1; funext l
      rcases eq_or_ne l i with rfl | h
      · simp
      · simp [h]
    simp only [h, ← pair_update_smul]
    rw [hupd i fun o u => wt o * w i o u, pair_update_sum, Fintype.sum_option]
    simp [w, pair_update]
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := B) (fun τ _ => mul_nonneg hC (hA0 τ))
    (fun τ _ => mul_nonneg (sum_nonneg fun i _ => wt_nonneg (τ i)) (hA0 τ)) fun τ _ => hfix τ
  rwa [← mul_sum, hA, hB, hH] at h

end Pair

end Paper1Signs
