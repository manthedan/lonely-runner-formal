module

public import Paper2UniformShift.Certificate
import Mathlib.Tactic

/-! # From one modulus to the next

`Kill M x` says that six runners whose speeds are congruent modulo `M` to an affine image of the
pattern `x` satisfy the theorem. It follows from a certificate for `x`, or from `Kill (2 M) y` for
the lifts `y` of `x` to the modulus `2 M`. For the patterns that survive at every modulus, the lifts
other than the pattern itself are eliminated by certificates that do not depend on `M`. -/

@[expose] public section

namespace Paper2

/-- The runners `0, …, 5` have different speeds. -/
def Inj6 (v : ℕ → ℤ) : Prop := ∀ a < 6, ∀ b < 6, a ≠ b → v a ≠ v b

/-- The runners `0, …, 5` can always be gathered within `9 / 34`. -/
def Good (v : ℕ → ℤ) : Prop :=
  ∀ α : ℕ → Circ, ∃ t c : Circ, ∀ l < 6, ‖α l + v l • t - c‖ ≤ 9 / 34

/-- The four exceptional sets of speeds. -/
def specials : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5], [0, 1, 2, 4, 5, 6], [0, 1, 2, 3, 4, 6], [0, 1, 2, 3, 4, 7]]

/-- The speeds are an affine image of an exceptional set. -/
def Special (v : ℕ → ℤ) : Prop := ∃ P ∈ specials, ∃ a b : ℤ, ∀ l < 6, v l = a + b * nth P l

/-- The speeds are congruent to an affine image of `x`, with a unit as the factor. -/
def Near (M : ℕ) (x : List ℕ) (v : ℕ → ℤ) : Prop :=
  ∃ u c : ℤ, IsCoprime u M ∧ ∀ l < 6, (M : ℤ) ∣ v l - (u * nth x l + c)

/-- The theorem holds for speeds congruent to affine images of `x` that do not all have the same
parity. -/
def Kill (M : ℕ) (x : List ℕ) : Prop := ∀ v : ℕ → ℤ, Inj6 v →
  (∃ i < 6, ∃ j < 6, (v i - v j) % 2 = 1) → Near M x v → Good v ∨ Special v

/-! ### Certificates -/

theorem near_time {N : ℕ} (hN : 0 < N) {y : List ℕ} {v : ℕ → ℤ} (h : Near N y v) (n : ℤ) :
    ∃ s C : Circ, ∀ l < 6, v l • s = ((nth y l * n / N : ℝ) : Circ) + C := by
  obtain ⟨u, c, ⟨a, b, hab⟩, h⟩ := h
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨((a * n / N : ℝ) : Circ), ((c * (a * n) / N : ℝ) : Circ), fun l hl => ?_⟩
  obtain ⟨w, hw⟩ := h l hl
  have h1 : (v l : ℝ) = u * nth y l + c + N * w := by
    have : v l = u * nth y l + c + N * w := by linarith
    exact_mod_cast this
  have h2 : (a * u + b * N : ℝ) = 1 := by exact_mod_cast hab
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add, ← sub_eq_zero, ← AddCircle.coe_sub, zsmul_eq_mul,
    ← coe_int_eq_zero (w * (a * n) - nth y l * b * n)]
  congr 1
  rw [h1]; push_cast; field_simp
  linear_combination (nth y l * n : ℝ) * h2

theorem exists_lifts (M : ℕ) (hM : 0 < M) (α : ℕ → Circ) (v : ℕ → ℤ) (t : Circ) :
    ∃ β : ℕ → ℝ, ∀ l, ((β l / M : ℝ) : Circ) = α l + v l • t := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  choose r hr using fun l => QuotientAddGroup.mk_surjective (α l + v l • t)
  exact ⟨fun l => r l * M, fun l => by rw [mul_div_cancel_right₀ _ hMr]; exact hr l⟩

/-- A certificate gathers all runners with speeds near the pattern within `L / (2 M)`. -/
theorem gathered_of_chk {M L : ℕ} {x : List ℕ} {c : Cert} (hc : chk M L x c = true) {v : ℕ → ℤ}
    (hv : Inj6 v) (hn : Near M x v) (α : ℕ → Circ) :
    ∃ t c : Circ, ∀ l < 6, ‖α l + v l • t - c‖ ≤ L / (2 * M) := by
  obtain ⟨hM, t, ht⟩ := chk_sound hc hv α
  obtain ⟨β, hβ⟩ := exists_lifts M hM α v t
  obtain ⟨n, c', h⟩ := ht β fun l _ => hβ l
  obtain ⟨s, C, hs⟩ := near_time hM hn n
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨t + s, (((c' + L / 2) / M : ℝ) : Circ) + C, fun l hl => ?_⟩
  obtain ⟨k, h1, h2⟩ := h l hl
  rw [smul_add, ← add_assoc, ← hβ l, hs l hl, ← add_assoc, add_sub_add_right_eq_sub,
    ← AddCircle.coe_add]
  refine norm_coe_sub_le (n := -k) ?_
  have e : β l / M + nth x l * n / M - (c' + L / 2) / M - (-k : ℤ)
      = (β l + nth x l * n + M * k - (c' + L / 2)) / M := by push_cast; field_simp; ring
  have e2 : (L : ℝ) / (2 * M) = L / 2 / M := by field_simp
  rw [e, e2, abs_div, abs_of_pos hMr]
  gcongr
  rw [abs_le]
  constructor <;> linarith

theorem kill_of_chk {M L : ℕ} {x : List ℕ} {c : Cert} (hc : chk M L x c = true)
    (hL : 17 * L ≤ 9 * M) : Kill M x := by
  intro v hv _ hn
  refine Or.inl fun α => ?_
  obtain ⟨t, c, h⟩ := gathered_of_chk hc hv hn α
  have hMr : (0 : ℝ) < M := by exact_mod_cast (chk_sound hc hv α).1
  have hLr : (17 * L : ℝ) ≤ 9 * M := by exact_mod_cast hL
  refine ⟨t, c, fun l hl => (h l hl).trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### Lifts to twice the modulus -/

/-- The lift of the pattern `x` given by the binary digits `z`. -/
def lift (M : ℕ) (x z : List ℕ) : List ℕ := List.zipWith (fun a b => a + M * b) x z

/-- The lists of six binary digits that start with zero. -/
def signs : List (List ℕ) :=
  [0, 1].flatMap fun a => [0, 1].flatMap fun b => [0, 1].flatMap fun c => [0, 1].flatMap fun d =>
    [0, 1].map fun e => [0, a, b, c, d, e]

/-- All entries have the same parity. -/
def constPar (y : List ℕ) : Bool := y.all fun a => Nat.beq (a % 2) (nth y 0 % 2)

/-- Every lift of `x` whose digit `i` is zero has constant parity, or is in the list `A`, or has a
certificate. -/
def kids (M : ℕ) (x : List ℕ) (i : ℕ) (A : List (List ℕ)) : List (List ℕ) → List Cert → Bool
  | [], _ => true
  | z :: zs, cs =>
    if nth z i = 1 ∨ constPar (lift M x z) = true ∨ lift M x z ∈ A then kids M x i A zs cs
    else match cs with
      | [] => false
      | c :: cs => chk (2 * M) (18 * M / 17) (lift M x z) c && kids M x i A zs cs

/-- The check for all lifts of `x`. If `M` is even, the entries `0` and `i` of `x` have different
parity. -/
def node (M : ℕ) (x : List ℕ) (i : ℕ) (A : List (List ℕ)) (cs : List Cert) : Bool :=
  Nat.beq x.length 6 && Nat.blt 0 M &&
    decide ((M % 2 = 1 ∧ i = 0) ∨ (M % 2 = 0 ∧ i < 6 ∧ (nth x i + nth x 0) % 2 = 1)) &&
    kids M x i A signs cs

theorem nth_zipWith (f : ℕ → ℕ → ℕ) : ∀ {x z : List ℕ} {l : ℕ}, l < x.length → l < z.length →
    nth (List.zipWith f x z) l = f (nth x l) (nth z l)
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: x, b :: z, 0, _, _ => rfl
  | a :: x, b :: z, l + 1, h1, h2 =>
    nth_zipWith f (x := x) (z := z) (l := l) (by simpa using h1) (by simpa using h2)

theorem signs_length : ∀ z ∈ signs, z.length = 6 := by decide

theorem exists_signs (w : ℕ → ℤ) (h0 : w 0 % 2 = 0) :
    ∃ z ∈ signs, ∀ l < 6, (2 : ℤ) ∣ w l - nth z l := by
  have key : ∀ a : ℤ, ∃ b ∈ [0, 1], (2 : ℤ) ∣ a - (b : ℕ) := by
    intro a
    rcases Int.emod_two_eq_zero_or_one a with h | h
    · exact ⟨0, by simp, by push_cast; omega⟩
    · exact ⟨1, by simp, by push_cast; omega⟩
  obtain ⟨a, ha, ha'⟩ := key (w 1); obtain ⟨b, hb, hb'⟩ := key (w 2)
  obtain ⟨c, hc, hc'⟩ := key (w 3); obtain ⟨d, hd, hd'⟩ := key (w 4)
  obtain ⟨e, he, he'⟩ := key (w 5)
  refine ⟨[0, a, b, c, d, e], ?_, fun l hl => ?_⟩
  · simp only [signs, List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, b, hb, c, hc, d, hd, e, he, rfl⟩
  · interval_cases l
    · exact Int.dvd_of_emod_eq_zero (by simpa [nth] using h0)
    all_goals assumption

theorem constPar_near {N : ℕ} (hN : 2 ∣ N) {y : List ℕ} (hy : y.length = 6)
    (h : constPar y = true) {v : ℕ → ℤ} (hn : Near N y v) {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    (v i - v j) % 2 ≠ 1 := by
  obtain ⟨u, c, -, hc⟩ := hn
  have key : ∀ l < 6, ∃ q : ℤ, (nth y l : ℤ) = nth y 0 + 2 * q := by
    intro l hl
    have h1 : ∀ (y : List ℕ) (l : ℕ), l < y.length → nth y l ∈ y := by
      intro y
      induction y with
      | nil => simp
      | cons a y ih =>
        intro l hl
        cases l with
        | zero => simp [nth]
        | succ l => exact List.mem_cons_of_mem _ (ih l (by simpa using hl))
    have h2 := Nat.eq_of_beq_eq_true (List.all_eq_true.1 h _ (h1 y l (by omega)))
    exact ⟨((nth y l : ℤ) - nth y 0) / 2, by omega⟩
  obtain ⟨p, hp⟩ := key i hi; obtain ⟨q, hq⟩ := key j hj
  have hN' : (2 : ℤ) ∣ N := by exact_mod_cast hN
  obtain ⟨a, ha⟩ := hN'.trans (hc i hi); obtain ⟨b, hb⟩ := hN'.trans (hc j hj)
  have : v i - v j = 2 * (a - b + u * (p - q)) := by
    rw [hp] at ha; rw [hq] at hb; linear_combination ha - hb
  omega

theorem kids_sound {M : ℕ} (hM : 0 < M) {x : List ℕ} (hx : x.length = 6) {i : ℕ}
    {A : List (List ℕ)} (hA : ∀ y ∈ A, Kill (2 * M) y) : ∀ (zs : List (List ℕ)) (cs : List Cert),
    (∀ z ∈ zs, z.length = 6) → kids M x i A zs cs = true →
    ∀ z ∈ zs, nth z i = 1 ∨ Kill (2 * M) (lift M x z)
  | [], _, _, _ => by simp
  | z :: zs, cs, hz, h => by
    rw [kids.eq_def] at h
    simp only at h
    split at h
    · rename_i hc
      refine List.forall_mem_cons.2 ⟨?_, kids_sound hM hx hA zs cs
        (fun z' h' => hz z' (List.mem_cons_of_mem _ h')) h⟩
      rcases hc with hc | hc | hc
      · exact Or.inl hc
      · refine Or.inr fun v _ ⟨i, hi, j, hj, hij⟩ hn => ?_
        refine absurd hij (constPar_near (Dvd.intro _ rfl) ?_ hc hn hi hj)
        simp [lift, hx, hz z (by simp)]
      · exact Or.inr (hA _ hc)
    · match cs, h with
      | [], h => cases h
      | c :: cs, h =>
        simp only [Bool.and_eq_true] at h
        exact List.forall_mem_cons.2 ⟨Or.inr (kill_of_chk h.1
          (by have := Nat.mul_div_le (18 * M) 17; omega)), kids_sound hM hx hA zs cs
          (fun z' h' => hz z' (List.mem_cons_of_mem _ h')) h.2⟩

/-- Speeds near `x` modulo `M` are near a lift of `x` modulo `2 M`. -/
theorem exists_lift {M : ℕ} (hM : 0 < M) {x : List ℕ} (hx : x.length = 6) {i : ℕ}
    (hi : (M % 2 = 1 ∧ i = 0) ∨ (M % 2 = 0 ∧ i < 6 ∧ (nth x i + nth x 0) % 2 = 1)) {v : ℕ → ℤ}
    (h : Near M x v) : ∃ z ∈ signs, nth z i = 0 ∧ Near (2 * M) (lift M x z) v := by
  have hlift : ∀ z ∈ signs, ∀ l < 6, (nth (lift M x z) l : ℤ) = nth x l + M * nth z l := by
    intro z hz l hl
    rw [lift, nth_zipWith _ (by omega) (by rw [signs_length z hz]; exact hl)]; push_cast; ring
  have hz0 : ∀ z ∈ signs, nth z 0 = 0 ∧ ∀ l < 6, nth z l < 2 := by decide
  obtain ⟨u, c, hu, h⟩ := h
  rcases hi with ⟨hM1, rfl⟩ | ⟨hM0, hi, hpar⟩
  · -- `M` is odd: choose the factor odd, and the constant so that runner `0` has digit zero
    obtain ⟨u', hu', q, hq⟩ : ∃ u' : ℤ, u' % 2 = 1 ∧ ∃ q, u' = u + M * q := by
      rcases Int.emod_two_eq_zero_or_one u with h1 | h1
      · exact ⟨u + M, by omega, 1, by ring⟩
      · exact ⟨u, h1, 0, by ring⟩
    set c' : ℤ := c + M * (v 0 - u' * nth x 0 - c) with hc'
    have h2 : ∀ m : ℤ, (2 : ℤ) ∣ M * m - m := fun m =>
      Dvd.dvd.trans (show (2 : ℤ) ∣ M - 1 by omega) ⟨m, by ring⟩
    obtain ⟨z, hz, hz'⟩ := exists_signs (fun l => v l - u' * nth x l - c') (by
      have := h2 (v 0 - u' * nth x 0 - c)
      simp only [hc']; omega)
    have hcop : IsCoprime u' ((2 * M : ℕ) : ℤ) := by
      push_cast
      refine IsCoprime.mul_right ⟨1, -(u' / 2), by omega⟩ ?_
      rw [hq]; exact hu.add_mul_left_left q
    refine ⟨z, hz, (hz0 z hz).1, u', c', hcop, fun l hl => ?_⟩
    have h3 : (2 : ℤ) ∣ v l - (u' * nth (lift M x z) l + c') := by
      rw [hlift z hz l hl]
      have h4 := hz' l hl
      have h5 := h2 (u' * nth z l)
      have h6 : (2 : ℤ) ∣ u' * nth z l - nth z l :=
        Dvd.dvd.trans (show (2 : ℤ) ∣ u' - 1 by omega) ⟨nth z l, by ring⟩
      have h7 : v l - (u' * (nth x l + M * nth z l) + c') = (v l - u' * nth x l - c' - nth z l)
        - (M * (u' * nth z l) - u' * nth z l) - (u' * nth z l - nth z l) := by ring
      rw [h7]; exact ((h4.sub h5).sub h6)
    have h4 : (M : ℤ) ∣ v l - (u' * nth (lift M x z) l + c') := by
      obtain ⟨w, hw⟩ := h l hl
      rw [hlift z hz l hl]
      exact ⟨w - q * nth x l - u' * nth z l - (v 0 - u' * nth x 0 - c), by
        rw [hc', hq]; linear_combination hw⟩
    push_cast
    exact IsCoprime.mul_dvd ⟨-(M / 2 : ℤ), 1, by omega⟩ h3 h4
  · -- `M` is even: the constant fixes the digit of runner `0`, and the factor that of runner `i`
    obtain ⟨m, hm⟩ : (2 : ℤ) ∣ M := by omega
    have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    choose! w hw using h
    have hodd : u % 2 = 1 := by
      obtain ⟨a, b, hab⟩ := hu
      rcases Int.emod_two_eq_zero_or_one u with h1 | h1
      · obtain ⟨p, hp⟩ := Int.dvd_of_emod_eq_zero h1
        rw [hm, hp] at hab
        have : 2 * (a * p + b * m) = 1 := by linear_combination hab
        omega
      · exact h1
    obtain ⟨e, he⟩ : ∃ e : ℤ, (nth x i : ℤ) - nth x 0 = 2 * e + 1 :=
      ⟨((nth x i : ℤ) - nth x 0) / 2, by omega⟩
    set r : ℤ := w i - w 0 with hr
    set u' : ℤ := u + M * r with hu'
    set c' : ℤ := c + M * (w 0 - r * nth x 0) with hc'
    have h1 : ∀ l < 6, v l - u' * nth x l - c'
        = M * (w l - w 0 - r * (nth x l - nth x 0)) := by
      intro l hl; rw [hu', hc']; linear_combination hw l hl
    obtain ⟨z, hz, hz'⟩ := exists_signs (fun l => w l - w 0 - r * (nth x l - nth x 0)) (by simp)
    have hodd' : u' % 2 = 1 := by
      have : u' = u + 2 * (m * r) := by rw [hu', hm]; ring
      omega
    refine ⟨z, hz, ?_, u', c', ?_, fun l hl => ?_⟩
    · have h2 := hz' i hi
      have h3 := (hz0 z hz).2 i hi
      rw [he] at h2
      have h4 : w i - w 0 - r * (2 * e + 1) - (nth z i : ℤ) = -(2 * (r * e)) - nth z i := by
        rw [hr]; ring
      rw [h4] at h2; omega
    · push_cast
      refine IsCoprime.mul_right ⟨1, -(u' / 2), by omega⟩ ?_
      exact hu.add_mul_left_left r
    · obtain ⟨q, hq⟩ := hz' l hl
      obtain ⟨p, hp⟩ : ∃ p, u' = 2 * p + 1 := ⟨u' / 2, by omega⟩
      rw [hlift z hz l hl]
      refine ⟨q - p * nth z l, ?_⟩
      push_cast
      linear_combination h1 l hl + (M : ℤ) * hq - (M * nth z l : ℤ) * hp

/-- A pattern is eliminated if its lifts are. -/
theorem kill_of_node {M : ℕ} {x : List ℕ} {i : ℕ} {A : List (List ℕ)} {cs : List Cert}
    (h : node M x i A cs = true) (hA : ∀ y ∈ A, Kill (2 * M) y) : Kill M x := by
  simp only [node, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hM : 0 < M := Nat.blt_eq ▸ h2
  have hx := Nat.eq_of_beq_eq_true h1
  intro v hv hpar hn
  obtain ⟨z, hz, hzi, hn'⟩ := exists_lift hM hx h3 hn
  rcases kids_sound hM hx hA signs cs signs_length h4 z hz with h5 | h5
  · omega
  · exact h5 v hv hpar hn'

end Paper2
