module

public import Paper2UniformShift.Packed
public import Paper2UniformShift.Defs
import Mathlib.Tactic

/-! # A checker for gathering certificates

Positions are measured in units of `1 / M`, for a modulus `M`, and only the times `n / M` are used.
`Hits M L X β` says that at one of these times the runners with speeds `X` and starting points `β`
lie on an arc of length `L`. A certificate is a decision tree: each node names a time `n` and the
runner `k` at the start of the arc, and the starting points for which this fails are cut into convex
pieces by one difference bound for each runner. The tree is stored as a single number, and the
checker visits it in depth-first order. -/

@[expose] public section

namespace Paper2

/-- Evaluate a number before it is used. -/
@[inline] def force {α : Type} (n : ℕ) (f : ℕ → α) : α := match n with | 0 => f 0 | n + 1 => f (n + 1)

@[simp] theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

/-- The entry `i` of a list, or zero. -/
def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth l n

/-- Runner `k` starts the arc at time `n`. The runners `l, l + 1, …` with speeds in the list are
compared with runner `k`; the starting points for which runner `l` is outside of the arc are passed
to `rec`. -/
def loop (M L B k n xk : ℕ) (rec : ℕ → ℕ → Option ℕ) : List ℕ → ℕ → ℕ → ℕ → Option ℕ
  | [], _, _, c => some c
  | xl :: xs, l, D, c =>
    force ((n * (xl + M - xk)) % M) fun e =>
    force (2 * B - get D k l) fun lo =>
    force (get D l k) fun hi =>
    force ((lo + hi + M - L) / 2) fun a =>
    force (a - (a + e) % M) fun g =>
    bif Nat.beq ((g + e) % M) 0 then
      bif Nat.ble g lo then
        bif Nat.ble hi (g + L) then loop M L B k n xk rec xs (l + 1) D c
        else match rec (tight B D k l (2 * B - g - L)) c with
          | none => none
          | some c => loop M L B k n xk rec xs (l + 1) (tight B D l k (g + L)) c
      else match rec (tight B D l k g) c with
        | none => none
        | some c =>
          force (tight B D k l (2 * B - g)) fun D =>
          bif Nat.ble hi (g + L) then loop M L B k n xk rec xs (l + 1) D c
          else match rec (tight B D k l (2 * B - g - L)) c with
            | none => none
            | some c => loop M L B k n xk rec xs (l + 1) (tight B D l k (g + L)) c
    else none

/-- The decision tree. The last digit of `c` in base `6 M` is the next node `6 n + k`. -/
def solve (M L B : ℕ) (X : List ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | f + 1, D, c =>
    force D fun D =>
    force (c % (6 * M)) fun t =>
    force (t % 6) fun k =>
    force (t / 6) fun n =>
    force (c / (6 * M)) fun c =>
    force (nth X k) fun xk =>
    loop M L B k n xk (solve M L B X f) X 0 D c

/-! ### Soundness of the decision tree -/

attribute [local irreducible] pack

/-- At some time `n` all runners lie on an arc of length `L`, in units of `1 / M`. -/
def Hits (M L : ℕ) (X : List ℕ) (β : ℕ → ℝ) : Prop := ∃ (n : ℤ) (c : ℝ), ∀ l < 6, ∃ k : ℤ,
  c ≤ β l + nth X l * n + M * k ∧ β l + nth X l * n + M * k ≤ c + L

/-- The differences of `β` obey the table `D` with bias `B`. -/
def Zone (B D : ℕ) (β : ℕ → ℝ) : Prop := ∃ d : ℕ → ℕ, D = pack 36 d ∧ (∀ i < 36, d i ≤ 2 * B) ∧
  ∀ u < 6, ∀ v < 6, β u - β v ≤ d (6 * u + v) - B

theorem Zone.tight {B D a b c : ℕ} {β : ℕ → ℝ} (h : Zone B D β) (ha : a < 6) (hb : b < 6)
    (hB : 4 * B + c < 2 ^ 15) (hc : β a - β b ≤ c - B) : Zone B (tight B D a b c) β := by
  obtain ⟨d, rfl, hd, h⟩ := h
  have key : ∀ i < 36, β (i / 6) - β (i % 6) + 3 * B
      ≤ (d (6 * (i / 6) + a) + d (6 * b + i % 6) + c : ℕ) := by
    intro i hi
    have h1 := h (i / 6) (by omega) a ha
    have h2 := h b hb (i % 6) (by omega)
    push_cast; linarith
  have h2 : ∀ i < 36, 2 * B ≤ d (6 * (i / 6) + a) + d (6 * b + i % 6) + c := by
    intro i hi
    have h1 := key i hi
    have h3 := h (i % 6) (by omega) (i / 6) (by omega)
    have h4 : (d (6 * (i % 6) + i / 6) : ℝ) ≤ 2 * B := by exact_mod_cast hd _ (by omega)
    have h5 : (2 * B : ℝ) ≤ (d (6 * (i / 6) + a) + d (6 * b + i % 6) + c : ℕ) := by linarith
    exact_mod_cast h5
  refine ⟨_, tight_pack ha hb hd hB h2, fun i hi => (min_le_left _ _).trans (hd i hi),
    fun u hu v hv => ?_⟩
  have h1 := key (6 * u + v) (by omega)
  have h3 := h2 (6 * u + v) (by omega)
  have h4 := h u hu v hv
  rw [show (6 * u + v) / 6 = u by omega, show (6 * u + v) % 6 = v by omega] at h1 h3 ⊢
  rcases min_choice (d (6 * u + v)) (d (6 * u + a) + d (6 * b + v) + c - 2 * B) with h5 | h5
  · rw [h5]; exact h4
  · rw [h5, Nat.cast_sub h3]; push_cast at h1 ⊢; linarith

theorem Zone.get {B D u v : ℕ} {β : ℕ → ℝ} (h : Zone B D β) (hB : 2 * B < 2 ^ 16) (hu : u < 6)
    (hv : v < 6) : get D u v ≤ 2 * B ∧ β u - β v ≤ get D u v - B := by
  obtain ⟨d, rfl, hd, h⟩ := h
  rw [get_pack (fun i hi => (hd i hi).trans_lt hB) hu hv]
  exact ⟨hd _ (by omega), h u hu v hv⟩

section
variable {M L : ℕ} {X : List ℕ}

theorem loop_sound (hM : 26 * M < 2 ^ 15) (hM0 : 0 < M) (hL : L ≤ M) {k n : ℕ} (hk : k < 6)
    (hX : ∀ l, nth X l ≤ M) {rec : ℕ → ℕ → Option ℕ}
    (hrec : ∀ D c c' β, rec D c = some c' → Zone (4 * M) D β → Hits M L X β) :
    ∀ (xs : List ℕ) (l : ℕ), l + xs.length = 6 → (∀ i, nth xs i = nth X (l + i)) →
    ∀ (D c c' : ℕ) (β : ℕ → ℝ), loop M L (4 * M) k n (nth X k) rec xs l D c = some c' →
    Zone (4 * M) D β → (∀ l' < l, ∃ j : ℤ, 0 ≤ β l' - β k + (nth X l' - nth X k) * n + M * j ∧
      β l' - β k + (nth X l' - nth X k) * n + M * j ≤ L) → Hits M L X β
  | [], l, hl, _, D, c, c', β, _, _, h => by
    refine ⟨n, β k + nth X k * n, fun l' hl' => ?_⟩
    obtain ⟨j, h1, h2⟩ := h l' (by simp at hl; omega)
    refine ⟨j, ?_, ?_⟩ <;> push_cast <;> linarith
  | xl :: xs, l, hl, hxs, D, c, c', β, hc, hz, h => by
    have hl6 : l < 6 := by simp at hl; omega
    have hxl : xl = nth X l := by simpa [nth] using hxs 0
    have ih := loop_sound (n := n) hM hM0 hL hk hX hrec xs (l + 1) (by simp at hl; omega) (fun i => by
      have := hxs (i + 1); rw [nth] at this; rw [this]; congr 1; omega)
    simp only [loop, force_eq] at hc
    obtain ⟨hlo, hlo'⟩ := hz.get (by omega) hk hl6
    obtain ⟨hhi, hhi'⟩ := hz.get (by omega) hl6 hk
    set e := (n * (xl + M - nth X k)) % M with he
    set lo := 2 * (4 * M) - Paper2.get D k l
    set hi := Paper2.get D l k
    set a := (lo + hi + M - L) / 2
    set g := a - (a + e) % M
    have hg : g ≤ 9 * M := by omega
    have hlo2 : (lo : ℝ) - (4 * M : ℕ) ≤ β l - β k := by
      have : (lo : ℝ) = 2 * (4 * M : ℕ) - Paper2.get D k l := by
        simp only [lo]; rw [Nat.cast_sub hlo]; push_cast; ring
      rw [this]; linarith
    -- the step for runner `l` once its difference is known
    have step : (g + e) % M = 0 → (g : ℝ) - (4 * M : ℕ) ≤ β l - β k →
        β l - β k ≤ (g : ℝ) + L - (4 * M : ℕ) → ∀ l' < l + 1, ∃ j : ℤ,
        0 ≤ β l' - β k + (nth X l' - nth X k) * n + M * j ∧
        β l' - β k + (nth X l' - nth X k) * n + M * j ≤ L := by
      intro h0 h1 h2 l' hl'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with h3 | rfl
      · exact h l' h3
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨w, hw⟩ : ∃ w, n * (xl + M - nth X k) = M * w + e := ⟨_, (Nat.div_add_mod _ _).symm⟩
      have h4 : (g : ℝ) + e = M * q := by exact_mod_cast hq
      have h5 : (n : ℝ) * (nth X l' + M - nth X k) = M * w + e := by
        have h7 : ((xl + M - nth X k : ℕ) : ℝ) = nth X l' + M - nth X k := by
          rw [Nat.cast_sub (by have := hX k; omega), hxl]; push_cast; ring
        rw [← h7]; exact_mod_cast hw
      push_cast at h1 h2
      have h6 : β l' - β k + ((nth X l' : ℝ) - nth X k) * n + M * ((4 - q - w + n : ℤ) : ℝ)
          = β l' - β k - g + 4 * M := by push_cast; linear_combination h4 + h5
      exact ⟨4 - q - w + n, by rw [h6]; linarith, by rw [h6]; linarith⟩
    have hlow : Zone (4 * M) (Paper2.tight (4 * M) D k l (2 * (4 * M) - g - L)) β ∨
        β l - β k ≤ (g : ℝ) + L - (4 * M : ℕ) := by
      rcases le_total (β l - β k) ((g : ℝ) + L - (4 * M : ℕ)) with h1 | h1
      · exact Or.inr h1
      · refine Or.inl (hz.tight hk hl6 (by omega) ?_)
        have : (2 * (4 * M : ℕ) - g - L : ℝ) ≤ (2 * (4 * M) - g - L : ℕ) := by
          have : 2 * (4 * M) ≤ (2 * (4 * M) - g - L) + g + L := by omega
          have : ((2 * (4 * M) : ℕ) : ℝ) ≤ ((2 * (4 * M) - g - L) + g + L : ℕ) := by
            exact_mod_cast this
          push_cast at this ⊢; linarith
        linarith
    rcases hb : Nat.beq ((g + e) % M) 0 with _ | _
    · simp [hb] at hc
    have h0 : (g + e) % M = 0 := Nat.eq_of_beq_eq_true hb
    rw [hb, Bool.cond_true] at hc
    rcases hb1 : Nat.ble g lo with _ | _
    · rw [hb1, Bool.cond_false] at hc
      rcases hr : rec (Paper2.tight (4 * M) D l k g) c with _ | c1
      · simp [hr] at hc
      simp only [hr] at hc
      rcases le_total (β l - β k) ((g : ℝ) - (4 * M : ℕ)) with h1 | h1
      · exact hrec _ _ _ β hr (hz.tight hl6 hk (by omega) h1)
      have hz' : Zone (4 * M) (Paper2.tight (4 * M) D k l (2 * (4 * M) - g)) β := by
        refine hz.tight hk hl6 (by omega) ?_
        have : (2 * (4 * M : ℕ) - g : ℝ) ≤ (2 * (4 * M) - g : ℕ) := by
          have : 2 * (4 * M) ≤ (2 * (4 * M) - g) + g := by omega
          have : ((2 * (4 * M) : ℕ) : ℝ) ≤ ((2 * (4 * M) - g) + g : ℕ) := by exact_mod_cast this
          push_cast at this ⊢; linarith
        linarith
      rcases hb2 : Nat.ble hi (g + L) with _ | _
      · rw [hb2, Bool.cond_false] at hc
        rcases hr2 : rec (Paper2.tight (4 * M) (Paper2.tight (4 * M) D k l (2 * (4 * M) - g)) k l
          (2 * (4 * M) - g - L)) c1 with _ | c2
        · simp [hr2] at hc
        simp only [hr2] at hc
        rcases le_total (β l - β k) ((g : ℝ) + L - (4 * M : ℕ)) with h2 | h2
        · exact ih _ _ _ β hc (hz'.tight hl6 hk (by omega) (by push_cast at h2 ⊢; linarith))
            (step h0 h1 h2)
        · refine hrec _ _ _ β hr2 (hz'.tight hk hl6 (by omega) ?_)
          have : (2 * (4 * M : ℕ) - g - L : ℝ) ≤ (2 * (4 * M) - g - L : ℕ) := by
            have : 2 * (4 * M) ≤ (2 * (4 * M) - g - L) + g + L := by omega
            have : ((2 * (4 * M) : ℕ) : ℝ) ≤ ((2 * (4 * M) - g - L) + g + L : ℕ) := by
              exact_mod_cast this
            push_cast at this ⊢; linarith
          linarith
      · rw [hb2, Bool.cond_true] at hc
        have h3 : (hi : ℝ) ≤ g + L := by exact_mod_cast Nat.le_of_ble_eq_true hb2
        exact ih _ _ _ β hc hz' (step h0 h1 (by linarith))
    · rw [hb1, Bool.cond_true] at hc
      have h1 : (g : ℝ) - (4 * M : ℕ) ≤ β l - β k := by
        have : (g : ℝ) ≤ lo := by exact_mod_cast Nat.le_of_ble_eq_true hb1
        linarith
      rcases hb2 : Nat.ble hi (g + L) with _ | _
      · rw [hb2, Bool.cond_false] at hc
        rcases hr2 : rec (Paper2.tight (4 * M) D k l (2 * (4 * M) - g - L)) c with _ | c2
        · simp [hr2] at hc
        simp only [hr2] at hc
        rcases hlow with h2 | h2
        · exact hrec _ _ _ β hr2 h2
        · exact ih _ _ _ β hc (hz.tight hl6 hk (by omega) (by push_cast at h2 ⊢; linarith))
            (step h0 h1 h2)
      · rw [hb2, Bool.cond_true] at hc
        have h3 : (hi : ℝ) ≤ g + L := by exact_mod_cast Nat.le_of_ble_eq_true hb2
        exact ih _ _ _ β hc hz (step h0 h1 (by linarith))

theorem solve_sound (hM : 26 * M < 2 ^ 15) (hM0 : 0 < M) (hL : L ≤ M) (hX : ∀ l, nth X l ≤ M)
    (hX6 : X.length = 6) : ∀ (f D c c' : ℕ) (β : ℕ → ℝ), solve M L (4 * M) X f D c = some c' →
    Zone (4 * M) D β → Hits M L X β
  | 0, _, _, _, _, h, _ => by simp [solve] at h
  | f + 1, D, c, c', β, h, hz => by
    simp only [solve, force_eq] at h
    exact loop_sound hM hM0 hL (Nat.mod_lt _ (by norm_num)) hX
      (fun D c c' β => solve_sound hM hM0 hL hX hX6 f D c c' β) X 0 (by omega) (by simp) D _ c' β h
      hz (by simp)

end
end Paper2
