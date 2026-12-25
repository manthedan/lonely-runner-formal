module

public import Paper3RiffordArrival.RealChain
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Strict ratio bounds and the chain search

Lemma 2.2 of the manuscript, the calculus of strict upper bounds `vᵢ / vⱼ < Aᵢⱼ` on speed ratios, over any
linearly ordered field, and the chain search of Definition 2.3. The nodes of the search are exactly the
chains of real vectors with `v_k < Λ v₁`, and every node is realized by rational speeds.
-/

@[expose] public section
noncomputable section

namespace Paper3

open Set

section Calculus

variable {ι 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]

/-- Condition (2.6): positive entries, `Aᵢᵢ = 1`, the triangle inequality `Aᵢₗ ≤ Aᵢⱼ Aⱼₗ`, and
`Aᵢⱼ Aⱼᵢ > 1` for `i ≠ j`. -/
structure IsClosedBounds (A : ι → ι → 𝕜) : Prop where
  pos : ∀ i j, 0 < A i j
  diag : ∀ i, A i i = 1
  tri : ∀ i j l, A i l ≤ A i j * A j l
  cyc : ∀ i j, i ≠ j → 1 < A i j * A j i

/-- The system `vᵢ / vⱼ < Aᵢⱼ` for `i ≠ j`. -/
def RatioBounds (A : ι → ι → 𝕜) (v : ι → 𝕜) : Prop := ∀ i j, i ≠ j → v i / v j < A i j

/-- The update (2.8) by the further constraint `vᵢ / vⱼ < Q`: `A'ₗₘ = min (Aₗₘ, Aₗᵢ Q Aⱼₘ)`. -/
def updateBounds (A : ι → ι → 𝕜) (i j : ι) (Q : 𝕜) : ι → ι → 𝕜 :=
  fun l m => min (A l m) (A l i * Q * A j m)

variable [IsStrictOrderedRing 𝕜] {A : ι → ι → 𝕜} {v : ι → 𝕜} {K : Finset ι} {i j : ι} {Q : 𝕜}

theorem extension_lt (hA : IsClosedBounds A) (hv : ∀ i ∈ K, 0 < v i)
    (h : ∀ i ∈ K, ∀ l ∈ K, i ≠ l → v i / v l < A i l) {i l : ι} (hi : i ∈ K) (hl : l ∈ K) (j : ι)
    (hj : j ∉ K) : v i / A i j < A j l * v l := by
  rw [div_lt_iff₀ (hA.pos i j)]
  rcases eq_or_ne i l with rfl | hne
  · nlinarith [hA.cyc i j fun e => hj (e ▸ hi), hv i hi]
  · have h1 := (div_lt_iff₀ (hv l hl)).mp (h i hi l hl hne)
    nlinarith [mul_le_mul_of_nonneg_right (hA.tri i j l) (hv l hl).le]

/-- **Lemma 2.2(a).** The interval (2.7) is not empty. -/
theorem extension_nonempty (hA : IsClosedBounds A) (hK : K.Nonempty) (hv : ∀ i ∈ K, 0 < v i)
    (h : ∀ i ∈ K, ∀ l ∈ K, i ≠ l → v i / v l < A i l) (hj : j ∉ K) :
    K.sup' hK (fun i => v i / A i j) < K.inf' hK (fun l => A j l * v l) := by
  rw [Finset.sup'_lt_iff]
  intro i hi
  rw [Finset.lt_inf'_iff]
  exact fun l hl => extension_lt hA hv h hi hl j hj

/-- **Lemma 2.2(a).** The admissible values of `vⱼ` are exactly those in the open interval (2.7). -/
theorem extension_iff (hA : IsClosedBounds A) (hK : K.Nonempty) (hv : ∀ i ∈ K, 0 < v i) (x : 𝕜) :
    (0 < x ∧ ∀ i ∈ K, v i / x < A i j ∧ x / v i < A j i) ↔
      x ∈ Ioo (K.sup' hK fun i => v i / A i j) (K.inf' hK fun l => A j l * v l) := by
  rw [mem_Ioo, Finset.sup'_lt_iff, Finset.lt_inf'_iff]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨fun i hi => ?_, fun i hi => (div_lt_iff₀ (hv i hi)).mp (h i hi).2⟩
    rw [div_lt_iff₀ (hA.pos i j), mul_comm]
    exact (div_lt_iff₀ hx).mp (h i hi).1
  · rintro ⟨h1, h2⟩
    obtain ⟨i₀, hi₀⟩ := hK
    have hx : 0 < x := (div_pos (hv i₀ hi₀) (hA.pos i₀ j)).trans (h1 i₀ hi₀)
    refine ⟨hx, fun i hi => ⟨?_, (div_lt_iff₀ (hv i hi)).mpr (h2 i hi)⟩⟩
    rw [div_lt_iff₀ hx, mul_comm]
    exact (div_lt_iff₀ (hA.pos i j)).mp (h1 i hi)

/-- **Lemma 2.2(a).** Values that satisfy the bounds on a nonempty set of indices extend to a full
solution. Over `ℚ` this gives rational solutions. -/
theorem exists_extension [Fintype ι] (hA : IsClosedBounds A) (hK : K.Nonempty)
    (hv : ∀ i ∈ K, 0 < v i) (h : ∀ i ∈ K, ∀ l ∈ K, i ≠ l → v i / v l < A i l) :
    ∃ w, (∀ i ∈ K, w i = v i) ∧ (∀ i, 0 < w i) ∧ RatioBounds A w := by
  classical
  induction hn : Kᶜ.card generalizing K v with
  | zero =>
    have : ∀ i, i ∈ K := by
      rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hn
      simp [hn]
    exact ⟨v, fun _ _ => rfl, fun i => hv i (this i), fun i l hil => h i (this i) l (this l) hil⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ : (Kᶜ).Nonempty := Finset.card_pos.mp (by omega)
    have hj' : j ∉ K := Finset.mem_compl.mp hj
    obtain ⟨x, hx⟩ := exists_between (extension_nonempty hA hK hv h hj')
    obtain ⟨hx0, hx⟩ := (extension_iff hA hK hv x).mpr hx
    have hne : ∀ i ∈ K, i ≠ j := fun i hi e => hj' (e ▸ hi)
    obtain ⟨w, h1, h2, h3⟩ := ih (K := insert j K) (v := Function.update v j x)
      (Finset.insert_nonempty j K) (by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simpa using hx0
        · simpa [hne i hi] using hv i hi) (by
        intro i hi l hl hil
        rcases Finset.mem_insert.mp hi with rfl | hi' <;>
          rcases Finset.mem_insert.mp hl with rfl | hl'
        · exact absurd rfl hil
        · simpa [hne l hl'] using (hx l hl').2
        · simpa [hne i hi'] using (hx i hi').1
        · simpa [hne i hi', hne l hl'] using h i hi' l hl' hil) (by
        rw [Finset.compl_insert, Finset.card_erase_of_mem hj, hn, Nat.add_sub_cancel])
    refine ⟨w, fun i hi => ?_, h2, h3⟩
    rw [h1 i (Finset.mem_insert_of_mem hi), Function.update_of_ne (hne i hi)]

/-- **Lemma 2.2(a).** The system `vᵢ / vⱼ < Aᵢⱼ` is solvable, with any one of the values equal to `1`. -/
theorem exists_ratioBounds [Fintype ι] (hA : IsClosedBounds A) (i₀ : ι) :
    ∃ w, w i₀ = 1 ∧ (∀ i, 0 < w i) ∧ RatioBounds A w := by
  obtain ⟨w, h1, h2, h3⟩ := exists_extension (K := {i₀}) (v := fun _ => 1) hA
    (Finset.singleton_nonempty i₀) (fun _ _ => one_pos) (fun i hi l hl hil => by
      rw [Finset.mem_singleton] at hi hl
      exact absurd (hi.trans hl.symm) hil)
  exact ⟨w, h1 i₀ (Finset.mem_singleton_self _), h2, h3⟩

/-- **Lemma 2.2(b), first case.** If `Q Aⱼᵢ ≤ 1`, the constraint `vᵢ / vⱼ < Q` contradicts the system. -/
theorem update_unsolvable (hij : i ≠ j) (hQ : Q * A j i ≤ 1) (hv : ∀ i, 0 < v i)
    (h : RatioBounds A v) : ¬ v i / v j < Q := by
  intro hlt
  have h1 := h j i hij.symm
  have h2 : v i / v j * (v j / v i) = 1 := by
    have := (hv i).ne'; have := (hv j).ne'; field_simp
  have h3 := div_pos (hv i) (hv j)
  have h4 := div_pos (hv j) (hv i)
  nlinarith [mul_lt_mul'' hlt h1 h3.le h4.le]

omit [IsStrictOrderedRing 𝕜] in
theorem RatioBounds.le (hA : IsClosedBounds A) (hv : ∀ i, 0 < v i) (h : RatioBounds A v) (l m : ι) :
    v l / v m ≤ A l m := by
  rcases eq_or_ne l m with rfl | hne
  · rw [hA.diag, div_self (hv l).ne']
  · exact (h l m hne).le

/-- **Lemma 2.2(b), second case.** The system with the further constraint `vᵢ / vⱼ < Q` is equivalent
to the system of the updated matrix. -/
theorem ratioBounds_update_iff (hA : IsClosedBounds A) (hij : i ≠ j) (hv : ∀ i, 0 < v i)
    (hQ : 0 < Q) : RatioBounds (updateBounds A i j Q) v ↔ RatioBounds A v ∧ v i / v j < Q := by
  constructor
  · intro h
    refine ⟨fun l m hlm => (h l m hlm).trans_le (min_le_left _ _), ?_⟩
    refine (h i j hij).trans_le ((min_le_right _ _).trans_eq ?_)
    rw [hA.diag, hA.diag, one_mul, mul_one]
  · rintro ⟨h, hlt⟩ l m hlm
    refine lt_min (h l m hlm) ?_
    have h1 := h.le hA hv l i
    have h2 := h.le hA hv j m
    have e : v l / v m = v l / v i * (v i / v j) * (v j / v m) := by
      have := (hv i).ne'; have := (hv j).ne'; field_simp
    rw [e]
    have h3 := div_pos (hv l) (hv i)
    have h4 := div_pos (hv j) (hv m)
    have h5 : v l / v i * (v i / v j) < A l i * Q :=
      (mul_lt_mul_of_pos_left hlt h3).trans_le (mul_le_mul_of_nonneg_right h1 hQ.le)
    exact mul_lt_mul h5 h2 h4 (mul_pos (hA.pos l i) hQ).le

/-- **Lemma 2.2(b), second case.** If `Q Aⱼᵢ > 1`, the updated matrix again satisfies (2.6). -/
theorem IsClosedBounds.update (hA : IsClosedBounds A) (hQ0 : 0 < Q) (hQ : 1 < Q * A j i) :
    IsClosedBounds (updateBounds A i j Q) := by
  have hp := hA.pos
  have key : ∀ l m x, A l x * (A x i * Q * A j m) ≥ A l i * Q * A j m := fun l m x => by
    have := mul_le_mul_of_nonneg_right (hA.tri l x i) (mul_pos hQ0 (hp j m)).le
    linarith
  have key' : ∀ l m x, A l i * Q * A j x * A x m ≥ A l i * Q * A j m := fun l m x => by
    have := mul_le_mul_of_nonneg_left (hA.tri j x m) (mul_pos (hp l i) hQ0).le
    linarith
  have hloop : ∀ x, 1 < Q * (A j x * A x i) := fun x =>
    hQ.trans_le (mul_le_mul_of_nonneg_left (hA.tri j x i) hQ0.le)
  have hpos : ∀ l m, 0 < A l i * Q * A j m := fun l m => mul_pos (mul_pos (hp l i) hQ0) (hp j m)
  refine ⟨fun l m => lt_min (hp l m) (hpos l m), fun l => ?_, fun l x m => ?_, fun l m hlm => ?_⟩
  · rw [updateBounds, hA.diag, min_eq_left]
    linarith [hloop l]
  · simp only [updateBounds]
    rcases min_choice (A l x) (A l i * Q * A j x) with h1 | h1 <;>
      rcases min_choice (A x m) (A x i * Q * A j m) with h2 | h2 <;> rw [h1, h2]
    · exact (min_le_left _ _).trans (hA.tri l x m)
    · exact (min_le_right _ _).trans (key l m x)
    · exact (min_le_right _ _).trans (key' l m x)
    · refine (min_le_right _ _).trans ?_
      have := mul_lt_mul_of_pos_left (hloop x) (hpos l m)
      linarith
  · simp only [updateBounds]
    rcases min_choice (A l m) (A l i * Q * A j m) with h1 | h1 <;>
      rcases min_choice (A m l) (A m i * Q * A j l) with h2 | h2 <;> rw [h1, h2]
    · exact hA.cyc l m hlm
    · linarith [key l l m, hloop l]
    · linarith [key' l l m, hloop l]
    · have := mul_lt_mul'' (hloop l) (hloop m) zero_le_one zero_le_one
      linarith

end Calculus

/-! ### The chain search -/

/-- A node of the search: the current endpoint and a matrix of strict upper bounds on speed ratios. -/
abbrev SearchNode (k : ℕ) := Endpoint k × (Fin k → Fin k → ℚ)

/-- The initial matrix: `Aᵢⱼ = 1` for `i ≤ j` and `Aᵢⱼ = Λ` for `i > j`. -/
def rootBounds (k : ℕ) (Λ : ℚ) : Fin k → Fin k → ℚ := fun i j => if i ≤ j then 1 else Λ

/-- **Definition 2.3**, one step of the chain search. From the node `((i, u), A)` the search passes to
`(j, w)` with `j ≠ i`, `w = (k + 1) n + 1`, `n ≥ 1`, `w - 2 < u Aⱼᵢ` and `w Aᵢⱼ > u`, and it adds the two
constraints (2.5), `vⱼ / vᵢ < w / u` and `vᵢ / vⱼ < u / (w - 2)`, to the matrix. -/
def SearchStep {k : ℕ} (N N' : SearchNode k) : Prop :=
  N'.1.1 ≠ N.1.1 ∧ (∃ n : ℕ, 1 ≤ n ∧ N'.1.2 = (k + 1) * n + 1) ∧
    (N'.1.2 : ℚ) - 2 < N.1.2 * N.2 N'.1.1 N.1.1 ∧ (N.1.2 : ℚ) < N'.1.2 * N.2 N.1.1 N'.1.1 ∧
    N'.2 = updateBounds (updateBounds N.2 N'.1.1 N.1.1 (N'.1.2 / N.1.2)) N.1.1 N'.1.1
      (N.1.2 / (N'.1.2 - 2))

variable {k : ℕ} [NeZero k] {Λ : ℚ}

variable (k) in
/-- The first node of the search with ratio bound `Λ`. -/
def rootNode (Λ : ℚ) : SearchNode k := ((0, 1), rootBounds k Λ)

/-- A branch of the chain search with ratio bound `Λ`, without the first node. -/
def IsSearchPath (Λ : ℚ) (L : List (SearchNode k)) : Prop :=
  List.IsChain SearchStep (rootNode k Λ :: L)

/-- The last node of a branch. -/
def pathEnd (Λ : ℚ) (L : List (SearchNode k)) : SearchNode k :=
  (rootNode k Λ :: L).getLast (List.cons_ne_nil _ L)

omit [NeZero k] in
theorem isClosedBounds_root (hΛ : 1 < Λ) : IsClosedBounds (rootBounds k Λ) := by
  refine ⟨fun i j => ?_, fun i => by simp [rootBounds], fun i j l => ?_, fun i j hij => ?_⟩
  · unfold rootBounds; split_ifs <;> linarith
  · unfold rootBounds
    split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> try nlinarith
    exact absurd (h2.trans h3) h1
  · unfold rootBounds
    split_ifs with h1 h2 h2
    · exact absurd (le_antisymm h1 h2) hij
    · linarith
    · linarith
    · exact absurd (le_of_not_ge h1) h2

theorem ratioBounds_root_iff {v : Fin k → ℝ} (hv : ∀ i, 0 < v i) (hΛ : 1 < Λ) :
    RatioBounds (fun i j => (rootBounds k Λ i j : ℝ)) v ↔ StrictMono v ∧ ∀ i, v i < Λ * v 0 := by
  have hΛ' : (1 : ℝ) < Λ := by exact_mod_cast hΛ
  constructor
  · intro h
    have hm : StrictMono v := fun i j hij => by
      have := h i j hij.ne
      simp only [rootBounds, ite_eq_left hij.le, Rat.cast_one] at this
      exact (div_lt_one (hv j)).mp this
    refine ⟨hm, fun i => ?_⟩
    rcases eq_or_ne i 0 with rfl | hne
    · nlinarith [hv 0]
    · have hi : ¬ i ≤ 0 := fun h' => hne (le_antisymm h' (Fin.zero_le i))
      have := h i 0 hne
      simp only [rootBounds, hi, ite_false] at this
      exact (div_lt_iff₀ (hv 0)).mp this
  · rintro ⟨hm, h⟩ i j hij
    rw [div_lt_iff₀ (hv j)]
    simp only [rootBounds]
    split_ifs with h1
    · simpa using hm (lt_of_le_of_ne h1 hij)
    · have : v 0 ≤ v j := hm.monotone (Fin.zero_le j)
      nlinarith [h i]

theorem pathEnd_append (L : List (SearchNode k)) (N : SearchNode k) : pathEnd Λ (L ++ [N]) = N := by
  simp only [pathEnd, ← List.cons_append, List.getLast_append_singleton]

theorem isSearchPath_append_iff {L : List (SearchNode k)} {N : SearchNode k} :
    IsSearchPath Λ (L ++ [N]) ↔ IsSearchPath Λ L ∧ SearchStep (pathEnd Λ L) N := by
  rcases List.eq_nil_or_concat L with rfl | ⟨L', a, rfl⟩
  · simp [IsSearchPath, pathEnd]
  · rw [List.concat_eq_append, pathEnd_append, List.append_assoc, List.singleton_append]
    refine List.isChain_cons_split.trans ?_
    rw [List.isChain_pair]
    rfl

omit [NeZero k] in
/-- One step of the search, for the vectors that satisfy the bounds of the node. -/
theorem SearchStep.spec {N N' : SearchNode k} (h : SearchStep N N') (hA : IsClosedBounds N.2)
    (hN : IsEndpoint N.1) :
    IsClosedBounds N'.2 ∧ ∀ v : Fin k → ℝ, (∀ i, 0 < v i) →
      (RatioBounds (fun i j => (N'.2 i j : ℝ)) v ↔
        RatioBounds (fun i j => (N.2 i j : ℝ)) v ∧ RealJump v N.1 N'.1) := by
  obtain ⟨⟨i, u⟩, A⟩ := N
  obtain ⟨⟨j, w⟩, A'⟩ := N'
  obtain ⟨hne, hw, h1, h2, h3⟩ := h
  simp only at hne hw h1 h2 h3 hA hN ⊢
  have hu : 0 < u := by obtain ⟨n, hn⟩ := hN; simp only at hn; omega
  have hw2 : 2 < w := by
    obtain ⟨n, hn, rfl⟩ := hw
    have : 1 ≤ k * n := Nat.mul_pos i.pos hn
    nlinarith
  have hu' : (0 : ℚ) < u := by exact_mod_cast hu
  have hw2' : (2 : ℚ) < w := by exact_mod_cast hw2
  have hQ1 : (0 : ℚ) < w / u := div_pos (by linarith) hu'
  have hQ2 : (0 : ℚ) < u / (w - 2) := div_pos hu' (by linarith)
  have hB := hA.update (i := j) (j := i) hQ1 (by rwa [div_mul_eq_mul_div, one_lt_div hu'])
  have hlast : 1 < (u / (w - 2) : ℚ) * updateBounds A j i (w / u) j i := by
    rw [div_mul_eq_mul_div, one_lt_div (by linarith), updateBounds, hA.diag, hA.diag, one_mul,
      mul_one, mul_min_of_nonneg _ _ hu'.le, lt_min_iff]
    refine ⟨h1, ?_⟩
    rw [mul_div_cancel₀ _ hu'.ne']
    linarith
  have hC := hB.update (i := i) (j := j) hQ2 hlast
  rw [← h3] at hC
  refine ⟨hC, fun v hv => ?_⟩
  have cast_closed : ∀ {B : Fin k → Fin k → ℚ}, IsClosedBounds B →
      IsClosedBounds fun i j => (B i j : ℝ) := fun hB =>
    ⟨fun i j => by exact_mod_cast hB.pos i j, fun i => by exact_mod_cast hB.diag i,
      fun i j l => by exact_mod_cast hB.tri i j l, fun i j hij => by exact_mod_cast hB.cyc i j hij⟩
  have cast_update : ∀ (B : Fin k → Fin k → ℚ) (i j : Fin k) (Q : ℚ),
      (fun l m => ((updateBounds B i j Q l m : ℚ) : ℝ)) =
        updateBounds (fun l m => (B l m : ℝ)) i j (Q : ℝ) := fun B i j Q => by
    funext l m
    simp only [updateBounds]
    push_cast
    rfl
  rw [h3, cast_update,
    ratioBounds_update_iff (cast_closed hB) hne.symm hv (by exact_mod_cast hQ2), cast_update,
    ratioBounds_update_iff (cast_closed hA) hne hv (by exact_mod_cast hQ1), and_assoc]
  refine and_congr_right fun _ => ?_
  have hu'' : (0 : ℝ) < u := by exact_mod_cast hu
  have hw'' : (0 : ℝ) < (w : ℝ) - 2 := by
    have : (2 : ℝ) < w := by exact_mod_cast hw2
    linarith
  simp only [RealJump, Endpoint.value]
  push_cast
  rw [div_lt_div_iff₀ (hv i) hu'', div_lt_div_iff₀ (hv j) hw'', div_lt_div_iff₀ (hv j) (hv i),
    div_lt_div_iff₀ (hv i) (hv j)]
  constructor
  · rintro ⟨h4, h5⟩
    exact ⟨hne, hw, by linarith, by linarith⟩
  · rintro ⟨-, -, h4, h5⟩
    exact ⟨by linarith, by linarith⟩

/-- Along a branch of the search the bounds stay closed, and the bounds of the last node hold for a
vector exactly when `v₁ < ⋯ < v_k < Λ v₁` and the endpoints of the branch form a chain of the vector. -/
theorem searchPath_spec (hΛ : 1 < Λ) {L : List (SearchNode k)} (h : IsSearchPath Λ L) :
    IsClosedBounds (pathEnd Λ L).2 ∧ IsEndpoint (pathEnd Λ L).1 ∧
      chainEnd (L.map Prod.fst) = (pathEnd Λ L).1 ∧
      ∀ v : Fin k → ℝ, (∀ i, 0 < v i) →
        (RatioBounds (fun i j => ((pathEnd Λ L).2 i j : ℝ)) v ↔
          (StrictMono v ∧ ∀ i, v i < Λ * v 0) ∧ IsRealChain v (L.map Prod.fst)) := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨isClosedBounds_root hΛ, ⟨0, rfl⟩, rfl, fun v hv => ?_⟩
    rw [← ratioBounds_root_iff hv hΛ]
    exact (and_iff_left (List.isChain_singleton _)).symm
  | append_singleton L N ih =>
    rw [isSearchPath_append_iff] at h
    obtain ⟨h1, h2, h3, h4⟩ := ih h.1
    obtain ⟨h5, h6⟩ := h.2.spec h1 h2
    obtain ⟨n, -, hn⟩ := h.2.2.1
    rw [pathEnd_append, List.map_append, List.map_singleton, chainEnd_append]
    refine ⟨h5, ⟨n, hn⟩, rfl, fun v hv => ?_⟩
    rw [h6 v hv, h4 v hv, isRealChain_append_iff, List.isChain_pair, h3, and_assoc]

/-- Every chain of every vector with `v_k < Λ v₁` appears in the search. -/
theorem exists_searchPath (hΛ : 1 < Λ) {v : Fin k → ℝ} (hv : IsSpeeds v) (hr : ∀ i, v i < Λ * v 0)
    {l : List (Endpoint k)} (h : IsRealChain v l) :
    ∃ L, IsSearchPath Λ L ∧ L.map Prod.fst = l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], List.isChain_singleton _, rfl⟩
  | append_singleton l q ih =>
    rw [isRealChain_append_iff, List.isChain_pair] at h
    obtain ⟨L, h1, rfl⟩ := ih h.1
    obtain ⟨h2, h3, h4, h5⟩ := searchPath_spec hΛ h1
    have h6 := (h5 v hv.pos).mpr ⟨⟨hv.2, hr⟩, h.1⟩
    rw [h4] at h
    obtain ⟨-, hne, hw, h7, h8⟩ := h
    refine ⟨L ++ [(q, updateBounds (updateBounds (pathEnd Λ L).2 q.1 (pathEnd Λ L).1.1
      (q.2 / (pathEnd Λ L).1.2)) (pathEnd Λ L).1.1 q.1 ((pathEnd Λ L).1.2 / (q.2 - 2)))],
      isSearchPath_append_iff.mpr ⟨h1, hne, hw, ?_, ?_, rfl⟩, by simp⟩
    · have h9 := h6 _ _ hne
      rw [Endpoint.value, div_lt_div_iff₀ (hv.pos _) (hv.pos _)] at h7
      rw [div_lt_iff₀ (hv.pos _)] at h9
      have hu : (0 : ℝ) < ((pathEnd Λ L).1.2 : ℝ) := by
        obtain ⟨n, hn⟩ := h3
        rw [hn]; positivity
      have : ((q.2 : ℝ) - 2) < (pathEnd Λ L).1.2 * ((pathEnd Λ L).2 q.1 (pathEnd Λ L).1.1 : ℝ) := by
        nlinarith [hv.pos (pathEnd Λ L).1.1]
      exact_mod_cast this
    · have h9 := h6 _ _ hne.symm
      rw [Endpoint.value, Endpoint.value, div_lt_div_iff₀ (hv.pos _) (hv.pos _)] at h8
      rw [div_lt_iff₀ (hv.pos _)] at h9
      have hw' : (0 : ℝ) < (q.2 : ℝ) := by
        obtain ⟨n, -, hn⟩ := hw
        rw [hn]; positivity
      have : ((pathEnd Λ L).1.2 : ℝ) < q.2 * ((pathEnd Λ L).2 (pathEnd Λ L).1.1 q.1 : ℝ) := by
        nlinarith [hv.pos q.1]
      exact_mod_cast this

/-- Every node of the search is realized by rational speeds: the endpoints of the branch form a chain
of a vector `1 = v₁ < ⋯ < v_k < Λ`. -/
theorem searchPath_realized (hΛ : 1 < Λ) {L : List (SearchNode k)} (h : IsSearchPath Λ L) :
    ∃ v : Fin k → ℚ, v 0 = 1 ∧ StrictMono v ∧ (∀ i, v i < Λ) ∧
      IsRealChain (fun i => (v i : ℝ)) (L.map Prod.fst) := by
  obtain ⟨h1, -, -, h4⟩ := searchPath_spec hΛ h
  obtain ⟨w, hw0, hw, hb⟩ := exists_ratioBounds h1 0
  obtain ⟨⟨h5, h6⟩, h7⟩ := (h4 (fun i => (w i : ℝ)) fun i => by exact_mod_cast hw i).mp
    fun i j hij => by
      have : ((w i / w j : ℚ) : ℝ) < ((pathEnd Λ L).2 i j : ℚ) := Rat.cast_lt.mpr (hb i j hij)
      rwa [Rat.cast_div] at this
  refine ⟨w, hw0, fun i j hij => Rat.cast_lt.mp (h5 hij), fun i => ?_, h7⟩
  have := h6 i
  rw [hw0, Rat.cast_one, mul_one] at this
  exact_mod_cast this

/-- If the search with ratio bound `Λ` is finite, then for all vectors with `v_k < Λ v₁` the first
arrival is finite, and `T(v) = (k + 1) τ(v)` is the value of the last endpoint of a branch. -/
theorem tau_eq_of_finite_search (hΛ : 1 < Λ) {N : ℕ}
    (hN : ∀ L : List (SearchNode k), IsSearchPath Λ L → L.length ≤ N) {v : Fin k → ℝ}
    (hv : IsSpeeds v) (h0 : v 0 = 1) (hr : ∀ i, v i < Λ) :
    ∃ L, IsSearchPath Λ L ∧
      tau v = (((pathEnd Λ L).1.value v / (k + 1) : ℝ) : EReal) := by
  have hr' : ∀ i, v i < Λ * v 0 := by simpa [h0] using hr
  obtain ⟨l, h1, h2⟩ := exists_chain_tau_eq hv h0 (N := N) fun l hl => by
    obtain ⟨L, hL, rfl⟩ := exists_searchPath hΛ hv hr' hl
    simpa using hN L hL
  obtain ⟨L, hL, rfl⟩ := exists_searchPath hΛ hv hr' h1
  exact ⟨L, hL, by rw [h2, (searchPath_spec hΛ hL).2.2.1]⟩

end Paper3
