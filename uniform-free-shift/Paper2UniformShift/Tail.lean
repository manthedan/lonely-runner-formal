module

public import Paper2UniformShift.Lifting
import Mathlib.Tactic

/-! # All higher powers of two

For six patterns `P` the lift `P` itself survives at every modulus. If `M ≥ 272`, the speeds are near
the lift `P + M z` modulo `2 M`, and `z ≠ 0`, then a certificate modulo `2 Q` for the speeds
`2 P + Q z` and arcs of relative length at most `16 / 31` gives a time for the original speeds: a
time `n / (2 M)` with the parity of the certified `n'` lies within `1 / (2 M)` of `n' / Q`. So the
speeds are near `P` modulo every `272 * 2 ^ h`, and hence they are an affine image of `P`. -/

@[expose] public section

namespace Paper2

/-- The speeds modulo `2 Q` that model the lift `P + M z` for every large `M`. -/
def model (Q : ℕ) (P z : List ℕ) : List ℕ :=
  List.zipWith (fun p b => (2 * p + Q * b) % (2 * Q)) P z

/-- Certificates for all `z ≠ 0` whose digit `i` is zero. -/
def tails (P : List ℕ) (i : ℕ) : List (List ℕ) → List (ℕ × Cert) → Bool
  | [], _ => true
  | z :: zs, cs =>
    if nth z i = 1 ∨ z = [0, 0, 0, 0, 0, 0] then tails P i zs cs
    else match cs with
      | [] => false
      | (Q, c) :: cs => chk (2 * Q) (32 * Q / 31) (model Q P z) c && tails P i zs cs

/-- The check for all lifts of `P` other than `P`. -/
def tailNode (P : List ℕ) (i : ℕ) (cs : List (ℕ × Cert)) : Bool :=
  Nat.beq P.length 6 && P.all (fun p => Nat.ble p 7) &&
    decide (i < 6 ∧ (nth P i + nth P 0) % 2 = 1) && tails P i signs cs

/-- A time `n / N` with the parity of `n'` close to `n' / Q`. -/
theorem exists_parity (N Q : ℕ) (hN : 0 < N) (n' : ℤ) : ∃ n j : ℤ, n = n' + 2 * j ∧
    |(n / N - n' / Q : ℝ)| ≤ 1 / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set y : ℝ := (N * (n' / Q) - n') / 2 with hy
  refine ⟨n' + 2 * round y, round y, rfl, ?_⟩
  have h := abs_sub_round y
  have e : ((n' + 2 * round y : ℤ) : ℝ) / N - n' / Q = 2 * (round y - y) / N := by
    rw [hy]; push_cast; field_simp; ring
  rw [e, abs_div, abs_of_pos hNr, abs_mul, abs_sub_comm]
  gcongr
  rw [abs_two]; linarith

theorem good_of_model {M Q : ℕ} (hM : 272 ≤ M) {P z : List ℕ} (hP : P.length = 6)
    (hz : z.length = 6) (hP7 : ∀ l, nth P l ≤ 7) {c : Cert}
    (hc : chk (2 * Q) (32 * Q / 31) (model Q P z) c = true) {v : ℕ → ℤ} (hv : Inj6 v)
    (hn : Near (2 * M) (lift M P z) v) : Good v := by
  intro α
  obtain ⟨hQ, t, ht⟩ := chk_sound hc hv α
  obtain ⟨β, hβ⟩ := exists_lifts (2 * Q) hQ α v t
  obtain ⟨n', c', h⟩ := ht β fun l _ => hβ l
  obtain ⟨n, j, hnj, hδ⟩ := exists_parity (2 * M) Q (by omega) n'
  obtain ⟨s, C, hs⟩ := near_time (by omega) hn n
  have hQr : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hMr : (272 : ℝ) ≤ M := by exact_mod_cast hM
  set δ : ℝ := n / (2 * M : ℕ) - n' / Q with hδ'
  have hδ1 : |δ| ≤ 1 / 544 := hδ.trans (by
    push_cast; exact one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hL : ((32 * Q / 31 : ℕ) : ℝ) ≤ 32 * Q / 31 := by
    have := Nat.mul_div_le (32 * Q) 31
    have h1 : (31 * (32 * Q / 31 : ℕ) : ℝ) ≤ 32 * Q := by exact_mod_cast this
    linarith
  set L : ℝ := ((32 * Q / 31 : ℕ) : ℝ) with hLdef
  refine ⟨t + s, ((c' / (2 * Q) + L / (4 * Q) + 7 / 2 * δ : ℝ) : Circ) + C, fun l hl => ?_⟩
  obtain ⟨k, h1, h2⟩ := h l hl
  rw [smul_add, ← add_assoc, ← hβ l, hs l hl, ← add_assoc, add_sub_add_right_eq_sub,
    ← AddCircle.coe_add]
  have e1 : (nth (lift M P z) l : ℝ) = nth P l + M * nth z l := by
    rw [lift, nth_zipWith _ (by omega) (by omega)]; push_cast; ring
  obtain ⟨w, hw⟩ : ∃ w : ℕ, (nth (model Q P z) l : ℝ) = 2 * nth P l + Q * nth z l - 2 * Q * w := by
    refine ⟨(2 * nth P l + Q * nth z l) / (2 * Q), ?_⟩
    rw [model, nth_zipWith _ (by omega) (by omega), eq_sub_iff_add_eq]
    exact_mod_cast Nat.mod_add_div _ _
  rw [hw] at h1 h2
  have hMne : (M : ℝ) ≠ 0 := by positivity
  -- the position of runner `l`
  refine norm_coe_sub_le (n := j * nth z l + w * n' - k) ?_
  set p : ℝ := (β l + (2 * nth P l + Q * nth z l - 2 * Q * w) * n' + (2 * Q : ℕ) * k) / (2 * Q)
    with hp
  have e2 : β l / (2 * Q : ℕ) + nth (lift M P z) l * n / (2 * M : ℕ)
      - (c' / (2 * Q) + L / (4 * Q) + 7 / 2 * δ) - ((j * nth z l + w * n' - k : ℤ) : ℝ)
      = p - c' / (2 * Q) - L / (4 * Q) + (nth P l - 7 / 2) * δ := by
    have hn2 : (n : ℝ) = n' + 2 * j := by exact_mod_cast hnj
    have e3 : (nth z l : ℝ) * n / 2 = nth z l * n' / 2 + j * nth z l := by rw [hn2]; ring
    have e4 : (nth (lift M P z) l * n / (2 * M : ℕ) : ℝ)
        = nth P l * (δ + n' / Q) + nth z l * n / 2 := by
      rw [e1, hδ']; push_cast; field_simp; ring
    rw [e4, e3, hp]; push_cast; field_simp; ring
  rw [e2]
  have h3 : c' / (2 * Q) ≤ p := by rw [hp]; gcongr
  have h4 : p ≤ c' / (2 * Q) + L / (2 * Q) := by rw [hp, ← add_div]; gcongr
  have h5 : L / (4 * Q) ≤ 8 / 31 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h6 : L / (2 * Q) = 2 * (L / (4 * Q)) := by field_simp; ring
  have h7 : |((nth P l : ℝ) - 7 / 2) * δ| ≤ 7 / 2 * (1 / 544) := by
    rw [abs_mul]
    have h8 : (nth P l : ℝ) ≤ 7 := by exact_mod_cast hP7 l
    have h9 : (0 : ℝ) ≤ nth P l := Nat.cast_nonneg _
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hδ1 (abs_nonneg _) (by norm_num)
  have h8 := abs_le.1 h7
  rw [abs_le]
  constructor <;> linarith

theorem tails_sound {P : List ℕ} (hP : P.length = 6) (hP7 : ∀ l, nth P l ≤ 7) {i : ℕ} :
    ∀ (zs : List (List ℕ)) (cs : List (ℕ × Cert)), (∀ z ∈ zs, z.length = 6) →
    tails P i zs cs = true → ∀ z ∈ zs, nth z i = 1 ∨ z = [0, 0, 0, 0, 0, 0] ∨
      ∀ M ≥ 272, ∀ v, Inj6 v → Near (2 * M) (lift M P z) v → Good v
  | [], _, _, _ => by simp
  | z :: zs, cs, hz, h => by
    rw [tails.eq_def] at h
    simp only at h
    have hz' : ∀ z' ∈ zs, z'.length = 6 := fun z' h' => hz z' (List.mem_cons_of_mem _ h')
    split at h
    · rename_i hc
      refine List.forall_mem_cons.2 ⟨?_, tails_sound hP hP7 zs cs hz' h⟩
      rcases hc with hc | hc
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
    · match cs, h with
      | [], h => cases h
      | (Q, c) :: cs, h =>
        simp only [Bool.and_eq_true] at h
        exact List.forall_mem_cons.2 ⟨Or.inr (Or.inr fun M hM v hv hn =>
          good_of_model hM hP (hz z (by simp)) hP7 h.1 hv hn), tails_sound hP hP7 zs cs hz' h.2⟩

theorem near_step {P : List ℕ} {i : ℕ} {cs : List (ℕ × Cert)} (h : tailNode P i cs = true)
    {M : ℕ} (hM : 272 ≤ M) (hM2 : M % 2 = 0) {v : ℕ → ℤ} (hv : Inj6 v) (hg : ¬Good v)
    (hn : Near M P v) : Near (2 * M) P v := by
  simp only [tailNode, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h
  have hP := Nat.eq_of_beq_eq_true h1
  have hP7 := nth_le_of_all h2
  obtain ⟨z, hz, hzi, hn'⟩ := exists_lift (by omega) hP (Or.inr ⟨hM2, h3, h4⟩) hn
  rcases tails_sound hP hP7 signs cs signs_length h5 z hz with h6 | rfl | h6
  · omega
  · obtain ⟨u, c, hu, hc⟩ := hn'
    refine ⟨u, c, hu, fun l hl => ?_⟩
    have h7 := hc l hl
    rwa [lift, nth_zipWith _ (by omega) (by simpa using hl), show nth [0, 0, 0, 0, 0, 0] l = 0 by
      interval_cases l <;> rfl, mul_zero, add_zero] at h7
  · exact absurd (h6 M hM v hv hn') hg

/-- Speeds near `P` modulo every `272 * 2 ^ h` have the ratios of `P`. -/
theorem cross_of_near {P : List ℕ} {v : ℕ → ℤ} (h : ∀ h : ℕ, Near (272 * 2 ^ h) P v) {i j a b : ℕ}
    (hi : i < 6) (hj : j < 6) (ha : a < 6) (hb : b < 6) :
    (v i - v j) * (nth P a - nth P b) = (v a - v b) * (nth P i - nth P j) := by
  rw [← sub_eq_zero]
  set x := (v i - v j) * (nth P a - nth P b : ℤ) - (v a - v b) * (nth P i - nth P j) with hx
  refine Int.eq_zero_of_abs_lt_dvd (m := ((272 * 2 ^ x.natAbs : ℕ) : ℤ)) ?_ ?_
  · obtain ⟨u, c, -, hc⟩ := h x.natAbs
    obtain ⟨p, hp⟩ := hc i hi; obtain ⟨q, hq⟩ := hc j hj
    obtain ⟨r, hr⟩ := hc a ha; obtain ⟨s, hs⟩ := hc b hb
    exact ⟨(p - q) * (nth P a - nth P b) - (r - s) * (nth P i - nth P j), by
      rw [hx]; linear_combination (nth P a - nth P b : ℤ) * (hp - hq)
        - (nth P i - nth P j : ℤ) * (hr - hs)⟩
  · have h1 : x.natAbs < 2 ^ x.natAbs := Nat.lt_two_pow_self
    push_cast
    rw [Int.abs_eq_natAbs]
    have h2 : (x.natAbs : ℤ) < 2 ^ x.natAbs := by exact_mod_cast h1
    linarith

theorem near_all {P : List ℕ} {i : ℕ} {cs : List (ℕ × Cert)} (h : tailNode P i cs = true)
    {v : ℕ → ℤ} (hv : Inj6 v) (hg : ¬Good v) (hn : Near 272 P v) :
    ∀ h : ℕ, Near (272 * 2 ^ h) P v
  | 0 => by simpa using hn
  | k + 1 => by
    rw [show 272 * 2 ^ (k + 1) = 2 * (272 * 2 ^ k) by ring]
    exact near_step h (Nat.le_mul_of_pos_right _ (by positivity)) (by omega) hv hg
      (near_all h hv hg hn k)

/-- A pattern with a repeated entry is eliminated. -/
theorem kill_of_repeat {P : List ℕ} {i : ℕ} {cs : List (ℕ × Cert)} (h : tailNode P i cs = true)
    {a b : ℕ} (ha : a < 6) (hb : b < 6) (hab : a ≠ b) (e : nth P a = nth P b) : Kill 272 P := by
  intro v hv _ hn
  by_contra hg
  rw [not_or] at hg
  have h1 := near_all h hv hg.1 hn
  simp only [tailNode, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, h3, h4⟩, -⟩ := h
  have h2 := cross_of_near h1 ha hb h3 (by norm_num : 0 < 6)
  rw [e, sub_self, mul_zero, mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact hv a ha b hb hab (sub_eq_zero.1 h2)
  · omega

/-- The pattern of an exceptional set leads to the exceptional set. -/
theorem kill_of_special {P : List ℕ} {i : ℕ} {cs : List (ℕ × Cert)} (h : tailNode P i cs = true)
    (hP : P ∈ specials) (h0 : nth P 0 = 0) (h1 : nth P 1 = 1) : Kill 272 P := by
  intro v hv _ hn
  by_contra hg
  rw [not_or] at hg
  refine hg.2 ⟨P, hP, v 0, v 1 - v 0, fun l hl => ?_⟩
  have h2 := cross_of_near (near_all h hv hg.1 hn) hl (by norm_num : 0 < 6) (by norm_num : 1 < 6)
    (by norm_num : 0 < 6)
  rw [h0, h1] at h2
  push_cast at h2; linarith

end Paper2
