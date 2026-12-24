module

public import Paper2UniformShift.Checker
public import Paper2UniformShift.GatherFive
import Mathlib.Tactic

/-! # Certificates that start at a meeting

A certificate starts at a time when two, three or four runners are close together. Time shifts by
multiples of `1 / M` that do not move these runners then restrict the other runners, one after the
other. The remaining starting points form a box, which is the root of the decision tree. -/

@[expose] public section

namespace Paper2

/-- The runner and the bound of its position. -/
abbrev Box : Type := List (ℕ × ℕ)

/-- The runners that are close together at the start, and their positions relative to the first of
them. Two runners `i`, `j` meet. If the residues of `i`, `j`, `k` are equal, two of them meet and
the third is within `1 / 4`. If the residues of `i`, `j`, `a`, `b` are equal, these runners lie on
an arc of length `3 / 8`. -/
def start (M : ℕ) (X : List ℕ) : List ℕ → Option (ℕ × Bool × Box)
  | [i, j] => if i < 6 ∧ j < 6 ∧ i ≠ j then some (i, true, [(i, 0), (j, 0)]) else none
  | [i, j, k] => if (i < 6 ∧ j < 6 ∧ k < 6) ∧ [i, j, k].Nodup ∧ nth X j = nth X i ∧
      nth X k = nth X i then some (i, false, [(i, 0), (j, 0), (k, (M + 3) / 4)]) else none
  | [i, j, a, b] => if (i < 6 ∧ j < 6 ∧ a < 6 ∧ b < 6) ∧ [i, j, a, b].Nodup ∧ nth X j = nth X i ∧
      nth X a = nth X i ∧ nth X b = nth X i then
        some (i, false, [(i, 0), (j, (3 * M + 7) / 8), (a, (3 * M + 7) / 8), (b, (3 * M + 7) / 8)])
      else none
  | _ => none

/-- A stage `(l, m, d)`: the time shift `m / M` does not move the runners in the box relative to
runner `i`, and moves runner `l` by `d / M`. At the first stage after a meeting of two runners a
reflection halves the bound. -/
def stages (M : ℕ) (X : List ℕ) (i : ℕ) : List (ℕ × ℕ × ℕ) → Bool → Box → Option Box
  | [], _, P => some P
  | (l, m, d) :: r, h, P =>
    if l < 6 ∧ 0 < d ∧ d ≤ M ∧ (m * (nth X l + M - nth X i)) % M = d % M ∧
      ∀ p ∈ P, p.1 ≠ l ∧ (m * (nth X p.1 + M - nth X i)) % M = 0
    then stages M X i r false ((l, if h then (d + 1) / 2 else d) :: P) else none

/-- The bound for runner `l`. -/
def bound (M : ℕ) (P : Box) (l : ℕ) : ℕ := (P.lookup l).getD M

/-- The root of the decision tree. -/
def table (M : ℕ) (P : Box) : ℕ :=
  pack 36 fun i => if i / 6 = i % 6 then 4 * M else bound M P (i / 6) + 4 * M

/-- A certificate: the runners at the start, the stages, and the decision tree. -/
structure Cert where
  /-- the runners at the start -/
  runners : List ℕ
  /-- the time shifts -/
  shifts : List (ℕ × ℕ × ℕ)
  /-- the decision tree -/
  tree : ℕ

/-- Check a certificate for the speeds `X` modulo `M` and arcs of length `L / M`. -/
def chk (M L : ℕ) (X : List ℕ) (c : Cert) : Bool :=
  Nat.blt (26 * M) 32768 && Nat.blt 0 M && Nat.ble L M && Nat.beq X.length 6 &&
    X.all (fun x => Nat.ble x M) &&
  match start M X c.runners with
  | none => false
  | some (i, h, P) => match stages M X i c.shifts h P with
    | none => false
    | some P => (solve M L (4 * M) X 20 (table M P) c.tree).isSome

/-! ### Moves -/

section
variable {M L : ℕ} {X : List ℕ} {β β' : ℕ → ℝ}

/-- A time shift by a multiple of `1 / M`, a rotation, and other representatives. -/
theorem Hits.move (h : Hits M L X β') (m : ℤ) (c : ℝ)
    (H : ∀ l < 6, ∃ k : ℤ, β' l = β l + m * nth X l + c + M * k) : Hits M L X β := by
  obtain ⟨n, c', h⟩ := h
  refine ⟨n + m, c' - c, fun l hl => ?_⟩
  obtain ⟨k, hk⟩ := H l hl
  obtain ⟨j, h1, h2⟩ := h l hl
  rw [hk] at h1 h2
  refine ⟨j + k, ?_, ?_⟩ <;> push_cast <;> linarith

/-- A reflection. -/
theorem Hits.neg (h : Hits M L X fun l => -β l) : Hits M L X β := by
  obtain ⟨n, c, h⟩ := h
  refine ⟨-n, -c - L, fun l hl => ?_⟩
  obtain ⟨j, h1, h2⟩ := h l hl
  refine ⟨-j, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Runners with equal speeds can be exchanged. -/
theorem Hits.swap {a b : ℕ} (h : Hits M L X (β ∘ Equiv.swap a b)) (ha : a < 6) (hb : b < 6)
    (hab : nth X a = nth X b) : Hits M L X β := by
  obtain ⟨n, c, h⟩ := h
  refine ⟨n, c, fun l hl => ?_⟩
  have h1 : Equiv.swap a b l < 6 ∧ nth X (Equiv.swap a b l) = nth X l := by
    rcases eq_or_ne l a with rfl | h2
    · rw [Equiv.swap_apply_left]; exact ⟨hb, hab.symm⟩
    rcases eq_or_ne l b with rfl | h3
    · rw [Equiv.swap_apply_right]; exact ⟨ha, hab⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h2 h3]; exact ⟨hl, rfl⟩
  have h2 := h _ h1.1
  rwa [Function.comp_apply, Equiv.swap_apply_self, h1.2] at h2

/-- The runners in the box obey their bounds. -/
def InBox (P : Box) (β : ℕ → ℝ) : Prop := ∀ p ∈ P, 0 ≤ β p.1 ∧ β p.1 ≤ p.2

theorem exists_int_of_dvd {a b : ℕ} (hb : b ≤ M) {m d : ℕ} (h : (m * (a + M - b)) % M = d % M) :
    ∃ q : ℤ, (m : ℝ) * (a - b) = d + M * q := by
  have h1 := Nat.div_add_mod (m * (a + M - b)) M
  have h2 := Nat.div_add_mod d M
  rw [h] at h1
  have h3 : ((m * (a + M - b) : ℕ) : ℝ) = m * (a + M - b) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have h4 : ((m * (a + M - b) : ℕ) : ℝ) = M * (m * (a + M - b) / M : ℕ) + (d % M : ℕ) := by
    exact_mod_cast h1.symm
  have h5 : (d : ℝ) = M * (d / M : ℕ) + (d % M : ℕ) := by exact_mod_cast h2.symm
  refine ⟨(m * (a + M - b) / M : ℕ) - (d / M : ℕ) - m, ?_⟩
  rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
  linear_combination h4 - h3 - h5

theorem stages_sound (hM : 0 < M) (hX : ∀ l, nth X l ≤ M) {i : ℕ} :
    ∀ (st : List (ℕ × ℕ × ℕ)) (h : Bool) (P P' : Box) (β : ℕ → ℝ),
    stages M X i st h P = some P' → InBox P β → (h = true → ∀ p ∈ P, p.2 = 0) →
    (∀ p ∈ P, p.2 ≤ 4 * M) →
    ∃ β', (Hits M L X β' → Hits M L X β) ∧ InBox P' β' ∧ ∀ p ∈ P', p.2 ≤ 4 * M
  | [], h, P, P', β, hs, hP, _, hb => by
    simp only [stages, Option.some.injEq] at hs
    subst hs; exact ⟨β, id, hP, hb⟩
  | (l, m, d) :: r, h, P, P', β, hs, hP, h0, hb => by
    rw [stages] at hs
    split at hs
    case isFalse => cases hs
    rename_i hc
    obtain ⟨hl, hd, hdM, hm, hp⟩ := hc
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd
    obtain ⟨q, hq⟩ := exists_int_of_dvd (hX i) hm
    -- move runner `l` into `[0, d)`
    set s : ℤ := -⌊β l / d⌋ with hs'
    let β₁ : ℕ → ℝ := fun x => if x ∈ P.map Prod.fst then β x else
      if x = l then β l + s * d else β x + s * m * (nth X x - nth X i)
    have hlP : l ∉ P.map Prod.fst := by
      intro h1; obtain ⟨p, hp1, hp2⟩ := List.mem_map.1 h1; exact (hp p hp1).1 hp2
    have h1l : β₁ l = β l + s * d := by simp only [β₁]; rw [ite_eq_right hlP, ite_true]
    have h1p : ∀ p ∈ P, β₁ p.1 = β p.1 := fun p hp1 =>
      ite_eq_left (List.mem_map_of_mem hp1)
    have mv : Hits M L X β₁ → Hits M L X β := by
      intro H
      refine H.move (s * m) (-(s * m * nth X i)) fun x _ => ?_
      by_cases h1 : x ∈ P.map Prod.fst
      · obtain ⟨p, hp1, rfl⟩ := List.mem_map.1 h1
        obtain ⟨q', hq'⟩ := exists_int_of_dvd (d := 0) (hX i) (by simpa using (hp p hp1).2)
        refine ⟨-(s * q'), ?_⟩
        rw [h1p p hp1]; push_cast at hq' ⊢; linear_combination (-(s : ℝ)) * hq'
      · by_cases h2 : x = l
        · subst h2
          refine ⟨-(s * q), ?_⟩
          rw [h1l]; push_cast; linear_combination (-(s : ℝ)) * hq
        · refine ⟨0, ?_⟩
          simp only [β₁]; rw [ite_eq_right h1, ite_eq_right h2]; push_cast; ring
    have h1 : 0 ≤ β₁ l ∧ β₁ l ≤ d := by
      have h2 := Int.floor_le (β l / d); have h3 := Int.lt_floor_add_one (β l / d)
      have h4 : β l = β l / d * d := by field_simp
      rw [h1l, hs']; push_cast
      constructor <;> nlinarith
    have hcase : ∃ β₂ : ℕ → ℝ, (Hits M L X β₂ → Hits M L X β) ∧
        InBox ((l, if h then (d + 1) / 2 else d) :: P) β₂ := by
      cases h with
      | false =>
        refine ⟨β₁, mv, fun p hp1 => ?_⟩
        rcases List.mem_cons.1 hp1 with rfl | hp1
        · simpa using h1
        · rw [h1p p hp1]; exact hP p hp1
      | true =>
        have h5 : (d : ℝ) / 2 ≤ ((d + 1) / 2 : ℕ) := by
          have : d ≤ 2 * ((d + 1) / 2) := by omega
          have : (d : ℝ) ≤ 2 * ((d + 1) / 2 : ℕ) := by exact_mod_cast this
          linarith
        rcases le_total (β₁ l) (d / 2) with h2 | h2
        · refine ⟨β₁, mv, fun p hp1 => ?_⟩
          rcases List.mem_cons.1 hp1 with rfl | hp1
          · simp only [ite_true]; exact ⟨h1.1, h2.trans h5⟩
          · rw [h1p p hp1]; exact hP p hp1
        · let β₂ : ℕ → ℝ := fun x => if x ∈ P.map Prod.fst then 0 else
            if x = l then d - β₁ l else -β₁ x + m * (nth X x - nth X i)
          refine ⟨β₂, fun H => mv ?_, fun p hp1 => ?_⟩
          · refine (H.move (β := fun x => -β₁ x) m (-(m * nth X i)) fun x _ => ?_).neg
            by_cases h3 : x ∈ P.map Prod.fst
            · obtain ⟨p, hp1, rfl⟩ := List.mem_map.1 h3
              obtain ⟨q', hq'⟩ := exists_int_of_dvd (d := 0) (hX i) (by simpa using (hp p hp1).2)
              have h4 : β p.1 = 0 := by
                have := hP p hp1; rw [h0 rfl p hp1, Nat.cast_zero] at this; linarith
              refine ⟨-q', ?_⟩
              simp only [β₂]; rw [ite_eq_left h3, h1p p hp1, h4]
              push_cast at hq' ⊢; linear_combination -hq'
            · by_cases h4 : x = l
              · subst h4
                refine ⟨-q, ?_⟩
                simp only [β₂]; rw [ite_eq_right h3, ite_true]; push_cast; linear_combination -hq
              · refine ⟨0, ?_⟩
                simp only [β₂]; rw [ite_eq_right h3, ite_eq_right h4]; push_cast; ring
          · rcases List.mem_cons.1 hp1 with rfl | hp1
            · simp only [β₂]; rw [ite_eq_right hlP]; simp only [ite_true]
              constructor <;> linarith
            · simp only [β₂]; rw [ite_eq_left (List.mem_map_of_mem hp1)]
              exact ⟨le_rfl, Nat.cast_nonneg _⟩
    obtain ⟨β₂, mv₂, hP₂⟩ := hcase
    obtain ⟨β', h1, h2, h3⟩ := stages_sound hM hX r false _ P' β₂ hs hP₂ (by simp) (by
      intro p hp1
      rcases List.mem_cons.1 hp1 with rfl | hp1
      · simp only; split_ifs <;> omega
      · exact hb p hp1)
    exact ⟨β', mv₂ ∘ h1, h2, h3⟩

theorem table_zone (hM : 0 < M) {P : Box} (hP : InBox P β) (hb : ∀ p ∈ P, p.2 ≤ 4 * M) :
    ∃ β', (Hits M L X β' → Hits M L X β) ∧ Zone (4 * M) (table M P) β' := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  let β' : ℕ → ℝ := fun x => if x ∈ P.map Prod.fst then β x else β x + M * (-⌊β x / M⌋ : ℤ)
  have key : ∀ l, 0 ≤ β' l ∧ β' l ≤ bound M P l ∧ bound M P l ≤ 4 * M := by
    intro l
    rcases h : P.lookup l with _ | b
    · have h1 : l ∉ P.map Prod.fst := by
        intro h1; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
        exact absurd (List.lookup_eq_none_iff.1 h p hp) (by simp)
      have h2 := Int.floor_le (β l / M); have h3 := Int.lt_floor_add_one (β l / M)
      have h4 : β l = β l / M * M := by field_simp
      simp only [β', bound]; rw [ite_eq_right h1, h]; push_cast
      refine ⟨by nlinarith, ?_, ?_⟩
      · simp only [Option.getD_none]; nlinarith
      · simp only [Option.getD_none]; omega
    · have h1 : (l, b) ∈ P := by
        obtain ⟨l₁, l₂, h2, -⟩ := List.lookup_eq_some_iff.1 h
        rw [h2]; simp
      simp only [β', bound]; rw [ite_eq_left (List.mem_map_of_mem h1), h]
      exact ⟨(hP _ h1).1, (hP _ h1).2, hb _ h1⟩
  refine ⟨β', fun H => H.move 0 0 fun x _ => ?_, _, rfl, fun i _ => ?_, fun u hu v hv => ?_⟩
  · by_cases h1 : x ∈ P.map Prod.fst
    · exact ⟨0, by simp only [β']; rw [ite_eq_left h1]; push_cast; ring⟩
    · exact ⟨-⌊β x / M⌋, by simp only [β']; rw [ite_eq_right h1]; push_cast; ring⟩
  · have := key (i / 6)
    split_ifs <;> omega
  · rw [show (6 * u + v) / 6 = u by omega, show (6 * u + v) % 6 = v by omega]
    have h1 := key u; have h2 := key v
    split_ifs with h
    · subst h; simp
    · push_cast; linarith

/-! ### The start -/

theorem exists_int_of_norm {x y ρ : ℝ} (h : ‖(x : Circ) - (y : Circ)‖ ≤ ρ) :
    ∃ n : ℤ, |x - y - n| ≤ ρ := by
  rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq] at h
  exact ⟨_, h⟩

theorem near_box (hM : 0 < M) {γ : ℕ → ℝ} {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : ((γ i / M : ℝ) : Circ) = ((γ j / M : ℝ) : Circ))
    (h2 : ‖((γ k / M : ℝ) : Circ) - ((γ i / M : ℝ) : Circ)‖ ≤ 1 / 4) :
    ∃ β', (Hits M L X β' → Hits M L X γ) ∧ InBox [(i, 0), (j, 0), (k, (M + 3) / 4)] β' := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨n₁, h1⟩ := exists_int_of_norm (x := γ i / M) (y := γ j / M) (ρ := 0)
    (by rw [h1, sub_self, norm_zero])
  obtain ⟨n₂, h2⟩ := exists_int_of_norm h2
  have h1 := abs_nonpos_iff.1 h1
  have h2 := abs_le.1 h2
  have e1 : γ i - γ j - M * n₁ = 0 := by
    have : γ i - γ j - M * n₁ = (γ i / M - γ j / M - n₁) * M := by field_simp
    rw [this, h1, zero_mul]
  have e2 : γ k - γ i - M * n₂ = (γ k / M - γ i / M - n₂) * M := by field_simp
  have h5 : (M : ℝ) / 4 ≤ ((M + 3) / 4 : ℕ) := by
    have : M ≤ 4 * ((M + 3) / 4) := by omega
    have : (M : ℝ) ≤ 4 * ((M + 3) / 4 : ℕ) := by exact_mod_cast this
    linarith
  let δ : ℕ → ℝ := fun l => γ l - γ i + if l = j then (M : ℝ) * n₁ else
    if l = k then -(M * n₂ : ℝ) else 0
  have hi : δ i = 0 := by simp only [δ]; rw [ite_eq_right hij, ite_eq_right hik]; ring
  have hj : δ j = 0 := by simp only [δ]; rw [ite_true]; linarith
  have hk : δ k = γ k - γ i - M * n₂ := by
    simp only [δ]; rw [ite_eq_right hjk.symm, ite_true]; ring
  have mv : Hits M L X δ → Hits M L X γ := fun H => H.move 0 (-γ i) fun l _ => by
    by_cases h3 : l = j
    · exact ⟨n₁, by simp only [δ]; rw [ite_eq_left h3]; push_cast; ring⟩
    by_cases h4 : l = k
    · exact ⟨-n₂, by simp only [δ]; rw [ite_eq_right h3, ite_eq_left h4]; push_cast; ring⟩
    · exact ⟨0, by simp only [δ]; rw [ite_eq_right h3, ite_eq_right h4]; push_cast; ring⟩
  rcases le_total 0 (δ k) with h3 | h3
  · refine ⟨δ, mv, ?_⟩
    simp only [InBox, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, hi, hj]
    refine ⟨by simp, by simp, ⟨h3, ?_⟩, trivial⟩
    rw [hk, e2]; nlinarith
  · refine ⟨fun l => -δ l, fun H => mv H.neg, ?_⟩
    simp only [InBox, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, hi, hj]
    refine ⟨by simp, by simp, ⟨by linarith, ?_⟩, trivial⟩
    rw [hk, e2]; nlinarith

theorem start_sound (hM : 0 < M) {s : List ℕ} {i : ℕ} {h : Bool} {P : Box}
    (hs : start M X s = some (i, h, P)) {v : ℕ → ℤ} (hv : ∀ a < 6, ∀ b < 6, a ≠ b → v a ≠ v b)
    (α : ℕ → Circ) : ((h = true → ∀ p ∈ P, p.2 = 0) ∧ ∀ p ∈ P, p.2 ≤ 4 * M) ∧
      ∃ t : Circ, ∀ β : ℕ → ℝ, (∀ l < 6, ((β l / M : ℝ) : Circ) = α l + v l • t) →
        ∃ β', (Hits M L X β' → Hits M L X β) ∧ InBox P β' := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  match s, hs with
  | [i, j], hs =>
    simp only [start] at hs
    split at hs
    case isFalse => cases hs
    rename_i hc
    obtain ⟨hi, hj, hij⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    obtain ⟨t, ht⟩ := exists_meet (hv _ hi _ hj hij) (α i) (α j)
    refine ⟨by simp, t, fun β hβ => ?_⟩
    obtain ⟨n, h1⟩ := exists_int_of_norm (x := β i / M) (y := β j / M) (ρ := 0)
      (by rw [hβ _ hi, hβ _ hj, ht, sub_self, norm_zero])
    have h1 := abs_nonpos_iff.1 h1
    have e1 : β i - β j - M * n = 0 := by
      have : β i - β j - M * n = (β i / M - β j / M - n) * M := by field_simp
      rw [this, h1, zero_mul]
    refine ⟨fun l => β l - β i + if l = j then (M : ℝ) * n else 0,
      fun H => H.move 0 (-β i) fun l _ => ?_, ?_⟩
    · by_cases h3 : l = j
      · exact ⟨n, by rw [ite_eq_left h3]; push_cast; ring⟩
      · exact ⟨0, by rw [ite_eq_right h3]; push_cast; ring⟩
    · simp only [InBox, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]
      rw [ite_eq_right hij, ite_true]
      refine ⟨by simp, ⟨by linarith, by push_cast; linarith⟩, trivial⟩
  | [i, j, k], hs =>
    simp only [start] at hs
    split at hs
    case isFalse => cases hs
    rename_i hc
    obtain ⟨⟨hi, hj, hk⟩, hn, hXj, hXk⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    have hij : i ≠ j := by rintro rfl; simp at hn
    have hik : i ≠ k := by rintro rfl; simp at hn
    have hjk : j ≠ k := by rintro rfl; simp at hn
    have vij := hv _ hi _ hj hij; have vik := hv _ hi _ hk hik; have vjk := hv _ hj _ hk hjk
    refine ⟨⟨by simp, ?_⟩, ?_⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]
      refine ⟨?_, ?_, ?_, trivial⟩ <;> omega
    obtain ⟨n, h | h | h⟩ := exists_level vij vik
    · obtain ⟨t, h1, h2⟩ := h.meet vij (α i) (α j) (α k)
      refine ⟨t, fun β hβ => near_box hM hij hik hjk ?_ ?_⟩
      · rw [hβ _ hi, hβ _ hj, h1]
      · rw [hβ _ hi, hβ _ hk]; exact h2
    · obtain ⟨t, h1, h2⟩ := h.meet vik (α i) (α k) (α j)
      refine ⟨t, fun β hβ => ?_⟩
      have e1 : Equiv.swap j k i = i := Equiv.swap_apply_of_ne_of_ne hij hik
      obtain ⟨β', h3, h4⟩ := near_box (L := L) (X := X) hM (γ := β ∘ Equiv.swap j k) hij hik hjk
        (by simp only [Function.comp_apply, e1, Equiv.swap_apply_left]
            rw [hβ _ hi, hβ _ hk, h1])
        (by simp only [Function.comp_apply, e1, Equiv.swap_apply_right]
            rw [hβ _ hi, hβ _ hj]; exact h2)
      exact ⟨β', fun H => (h3 H).swap hj hk (by rw [hXj, hXk]), h4⟩
    · obtain ⟨t, h1, h2⟩ := h.meet vjk (α j) (α k) (α i)
      refine ⟨t, fun β hβ => ?_⟩
      have e1 : Equiv.swap i k j = j := Equiv.swap_apply_of_ne_of_ne hij.symm hjk
      obtain ⟨β', h3, h4⟩ := near_box (L := L) (X := X) hM (γ := β ∘ Equiv.swap i k) hij hik hjk
        (by simp only [Function.comp_apply, e1, Equiv.swap_apply_left]
            rw [hβ _ hj, hβ _ hk, h1])
        (by simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
            rw [hβ _ hi, hβ _ hk, ← h1]; exact h2)
      exact ⟨β', fun H => (h3 H).swap hi hk hXk.symm, h4⟩
  | [i, j, a, b], hs =>
    simp only [start] at hs
    split at hs
    case isFalse => cases hs
    rename_i hc
    obtain ⟨⟨hi, hj, ha, hb⟩, hn, hXj, hXa, hXb⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    refine ⟨⟨by simp, ?_⟩, ?_⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]
      refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> omega
    have hn' : [v i, v j, v a, v b].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hn ⊢
      obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hn
      exact ⟨⟨hv _ hi _ hj h1, hv _ hi _ ha h2, hv _ hi _ hb h3⟩,
        ⟨hv _ hj _ ha h4, hv _ hj _ hb h5⟩, hv _ ha _ hb h6⟩
    obtain ⟨t, c, H⟩ := gathers_four (inj4 hn') ![α i, α j, α a, α b]
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine ⟨t, fun β hβ => ?_⟩
    have H1 : ∀ p ∈ ({i, j, a, b} : Finset ℕ), p < 6 ∧ nth X p = nth X i ∧
        ∃ n : ℤ, |β p / M - c - n| ≤ 3 / 16 := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro p (rfl | rfl | rfl | rfl)
      · exact ⟨hi, rfl, exists_int_of_norm (by rw [hβ _ hi]; exact H 0)⟩
      · exact ⟨hj, hXj, exists_int_of_norm (by rw [hβ _ hj]; exact H 1)⟩
      · exact ⟨ha, hXa, exists_int_of_norm (by rw [hβ _ ha]; exact H 2)⟩
      · exact ⟨hb, hXb, exists_int_of_norm (by rw [hβ _ hb]; exact H 3)⟩
    choose! h6 hXp n hr using H1
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image ({i, j, a, b} : Finset ℕ)
      (fun p => β p / M - c - n p) ⟨i, by simp⟩
    have hsw : ∀ q ∈ ({i, j, a, b} : Finset ℕ), Equiv.swap i p q ∈ ({i, j, a, b} : Finset ℕ) := by
      intro q hq
      rcases eq_or_ne q i with rfl | h2
      · rwa [Equiv.swap_apply_left]
      rcases eq_or_ne q p with rfl | h3
      · rw [Equiv.swap_apply_right]; simp
      · rwa [Equiv.swap_apply_of_ne_of_ne h2 h3]
    refine ⟨fun l => β (Equiv.swap i p l) - M * n (Equiv.swap i p l) - (β p - M * n p),
      fun G => (Hits.move G 0 (-(β p - M * n p)) fun l _ => ⟨-n (Equiv.swap i p l), ?_⟩).swap hi
        (h6 _ hp) (hXp _ hp).symm, ?_⟩
    · simp only [Function.comp_apply]; push_cast; ring
    have h8 : (3 * M : ℝ) / 8 ≤ ((3 * M + 7) / 8 : ℕ) := by
      have : 3 * M ≤ 8 * ((3 * M + 7) / 8) := by omega
      have : (3 * M : ℝ) ≤ 8 * ((3 * M + 7) / 8 : ℕ) := by exact_mod_cast this
      linarith
    have key : ∀ q ∈ ({i, j, a, b} : Finset ℕ),
        0 ≤ β (Equiv.swap i p q) - M * n (Equiv.swap i p q) - (β p - M * n p) ∧
        β (Equiv.swap i p q) - M * n (Equiv.swap i p q) - (β p - M * n p)
          ≤ ((3 * M + 7) / 8 : ℕ) := by
      intro q hq
      have h1 := hmin _ (hsw q hq)
      have h2 := abs_le.1 (hr _ (hsw q hq)); have h3 := abs_le.1 (hr _ hp)
      set q' := Equiv.swap i p q
      have e : β q' - M * n q' - (β p - M * n p)
          = ((β q' / M - c - n q') - (β p / M - c - n p)) * M := by field_simp; ring
      rw [e]
      constructor <;> nlinarith
    simp only [InBox, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]
    refine ⟨?_, key _ (by simp), key _ (by simp), key _ (by simp), trivial⟩
    rw [Equiv.swap_apply_left]; simp

theorem nth_le_of_all : ∀ {X : List ℕ}, X.all (fun x => Nat.ble x M) = true → ∀ l, nth X l ≤ M
  | [], _, _ => Nat.zero_le _
  | x :: X, h, l => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases l with
    | zero => exact Nat.le_of_ble_eq_true h.1
    | succ l => exact nth_le_of_all h.2 l

/-- **Soundness of the checker.** Runners with different speeds and arbitrary phases reach, at some
time `t`, a position from which the time shifts `n / M`, for the speeds `X`, gather them. -/
theorem chk_sound {c : Cert} (hc : chk M L X c = true) {v : ℕ → ℤ}
    (hv : ∀ a < 6, ∀ b < 6, a ≠ b → v a ≠ v b) (α : ℕ → Circ) :
    0 < M ∧ ∃ t : Circ, ∀ β : ℕ → ℝ,
      (∀ l < 6, ((β l / M : ℝ) : Circ) = α l + v l • t) → Hits M L X β := by
  simp only [chk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hc⟩ := hc
  have hM : 26 * M < 2 ^ 15 := by
    have := Nat.blt_eq ▸ h1; norm_num at this ⊢; exact this
  have hM0 : 0 < M := Nat.blt_eq ▸ h2
  have hL := Nat.le_of_ble_eq_true h3
  have hX6 := Nat.eq_of_beq_eq_true h4
  have hX := nth_le_of_all h5
  split at hc
  · cases hc
  rename_i i h P hs
  split at hc
  · cases hc
  rename_i P' hst
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨⟨h6, h7⟩, t, ht⟩ := start_sound (L := L) hM0 hs hv α
  refine ⟨hM0, t, fun β hβ => ?_⟩
  obtain ⟨β₁, m₁, hP₁⟩ := ht β hβ
  obtain ⟨β₂, m₂, hP₂, hb⟩ := stages_sound (L := L) hM0 hX c.shifts h P P' β₁ hst hP₁ h6 h7
  obtain ⟨β₃, m₃, hz⟩ := table_zone (L := L) (X := X) hM0 hP₂ hb
  exact m₁ (m₂ (m₃ (solve_sound hM hM0 hL hX hX6 _ _ _ _ _ hc' hz)))

end
end Paper2
