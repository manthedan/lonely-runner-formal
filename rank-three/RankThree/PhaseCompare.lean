module

public import RankThree.Phase
public import RankThree.Anchor
public import RankThree.SmoothCorrelation

/-! The normalized phases on a family of translates can be made nearly
constant on each cell of a partition independent of the frequency. -/
public section
namespace RankThree
open Finset
open scoped ComplexConjugate
variable {G ι : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {e : ℕ} [NeZero e]

private theorem chord (a b : ZMod e) :
    ‖ZMod.stdAddChar a - ZMod.stdAddChar b‖ = ‖ZMod.stdAddChar (a-b) - 1‖ := by
  rw [AddChar.map_sub_eq_div, div_sub_one (by intro h; have := ZMod.stdAddChar.norm_apply b; simp [h] at this),
    norm_div, AddChar.norm_apply, div_one]

private theorem corr_bound {N K L R X A : ℝ} (hN : 0 < N) (hK : 1 ≤ K)
    (hA : 0 < A) (hL : 1000*A*K^8 ≤ L) (hR : N ≤ 2*K^4*R) (hX : 0 ≤ X)
    (h : R^2 * X ≤ 3*N^2*(1/L)) : X ≤ 1/A := by
  have hk : 0 < K := by linarith
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  apply le_of_mul_le_mul_left _ (show 0 < N^2 by positivity)
  calc
    _ ≤ (2*K^4*R)^2 * X := by gcongr
    _ = 4*K^8*(R^2*X) := by ring
    _ ≤ 4*K^8*(3*N^2*(1/L)) := by gcongr
    _ = 12*K^8*N^2/L := by ring
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ hl hA]
      nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg N),
        show 0 ≤ A*K^8*N^2 by positivity]

theorem phase_compare_at [Nonempty ι] (hexp : ∀ x : G, e • x = 0)
    (S : Finset G) (K L A : ℕ) (hK : 1 ≤ K) (hA : 1 ≤ A) (hL : 1000*A*K^8 ≤ L)
    (hs : Fintype.card G ≤ K*S.card)
    (B : G → ZMod e) (u : ι → G) (v : ι → ZMod e)
    (h : ∀ i j, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a-b+u i=c-d+u j → ∃ z : ℤ, 8*L*|z| ≤ (e : ℤ) ∧
        (z : ZMod e) = (B a - B b + v i) - (B c - B d + v j)) :
    ∃ χ : G →+ ZMod e, ∀ i j,
      (∑ t, |smoothW S (t-u i) - smoothW S (t-u j)|) ≤ (Fintype.card G : ℝ)^2 / L →
      (A : ℤ)*|(v i + χ (u i) - (v j + χ (u j))).valMinAbs| ≤ (e : ℤ) := by
  let φ := fun g => ZMod.stdAddChar (B g)
  let phase := fun i => ZMod.stdAddChar (v i)
  have hn (x) : ‖φ x‖ = 1 := AddChar.norm_apply _ _
  have hw (i) : ‖phase i‖ = 1 := AddChar.norm_apply _ _
  have hK' : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hA' : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  have hL' : 1000*(A : ℝ)*(K : ℝ)^8 ≤ L := by exact_mod_cast hL
  have hL2 : 2 ≤ (L : ℝ) := by
    have := mul_le_mul hA' (one_le_pow₀ hK' (n := 8)) zero_le_one (by positivity)
    linarith
  have hl : 0 < (L : ℝ) := by linarith
  have he : 0 < (e : ℝ) := by exact_mod_cast NeZero.pos e
  have hpair (i j) (a) (ha : a ∈ S) (b) (hb : b ∈ S) (c) (hc : c ∈ S)
      (d) (hd : d ∈ S) (hij : a-b+u i=c-d+u j) :
      ‖φ a * conj (φ b) * phase i - φ c * conj (φ d) * phase j‖ ≤ 1/(L : ℝ) := by
    obtain ⟨z,hz,ez⟩ := h i j a ha b hb c hc d hd hij
    have hlab (x y i) : φ x * conj (φ y) * phase i = ZMod.stdAddChar (B x-B y+v i) := by
      rw [AddChar.map_add_eq_mul, AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
    rw [hlab, hlab, chord, ← ez]
    refine (phase_upper z).trans ?_
    rw [div_le_div_iff₀ he hl, one_mul, mul_right_comm]
    exact_mod_cast hz
  have hself (a) (ha : a ∈ S) (b) (hb : b ∈ S) (c) (hc : c ∈ S)
      (d) (hd : d ∈ S) (hab : a-b=c-d) :
      ‖φ a * conj (φ b) - φ c * conj (φ d)‖ ≤ 1/(L : ℝ) := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have hh := hpair i i a ha b hb c hc d hd (by rw [hab])
    rwa [← sub_mul, norm_mul, hw, mul_one] at hh
  obtain ⟨ψ,hψ⟩ := smooth_corr S K hK hs φ hn fun a ha b hb c hc d hd heq =>
    (hself a ha b hb c hc d hd heq).trans (by gcongr)
  obtain ⟨χ,hχ⟩ := character_lift ψ hexp
  refine ⟨χ, ?_⟩
  intro i j hnear
  rw [div_eq_mul_one_div] at hnear
  have hcmp := anchor_compare S φ hn _ _ _ _ (hw i) (hw j) ψ (by positivity)
    (hpair i j) hself hnear
  have hch := corr_bound (by positivity : 0 < (Fintype.card G : ℝ)) hK' (by positivity : 0 < (A : ℝ)) hL' hψ
    (norm_nonneg _) hcmp
  unfold phase at hch
  rw [← hχ, ← hχ, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, chord] at hch
  have hlow := (phase_lower _).trans hch
  rw [div_le_div_iff₀ he (by positivity : 0 < (A : ℝ))] at hlow
  have hr : (A : ℝ) * |((v i + χ (u i) - (v j + χ (u j))).valMinAbs : ℝ)| ≤ e := by
    linarith
  exact_mod_cast hr

theorem phase_compare [Nonempty ι] (hexp : ∀ x : G, e • x = 0)
    (S : Finset G) (K L : ℕ) (hK : 1 ≤ K) (hL : 10^8*K^8 ≤ L)
    (hs : Fintype.card G ≤ K*S.card)
    (B : G → ZMod e) (u : ι → G) (v : ι → ZMod e)
    (h : ∀ i j, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a-b+u i=c-d+u j → ∃ z : ℤ, 8*L*|z| ≤ (e : ℤ) ∧
        (z : ZMod e) = (B a - B b + v i) - (B c - B d + v j)) :
    ∃ χ : G →+ ZMod e, ∀ i j,
      (∑ t, |smoothW S (t-u i) - smoothW S (t-u j)|) ≤ (Fintype.card G : ℝ)^2 / L →
      100000*|(v i + χ (u i) - (v j + χ (u j))).valMinAbs| ≤ (e : ℤ) :=
  phase_compare_at hexp S K L 100000 hK (by decide) hL hs B u v h

end RankThree
