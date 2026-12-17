module

public import RankThree.LineLift
public import RankThree.Consequences

/-! Weighted cancellation in quotient dimension one, and the remaining
two-dimensional statement. -/

@[expose] public section
namespace RankThree
open Finset Module
open scoped Classical

variable {ι G : Type} [AddCommGroup G] [Fintype G] {p q : ℕ}
  [Fact p.Prime] [Module (ZMod p) G]

theorem line_cancel (W : Submodule (ZMod p) G) (hd : finrank (ZMod p) G = 3)
    (hw : finrank (ZMod p) W = 2) {M : ℤ} (hm : 0 ≤ M) (he : 200*M < ((p*q : ℕ) : ℤ))
    (T : Finset ι) (y : ι → G) (hy : ∀ i ∈ T, y i ∉ W)
    (f : Finset ι → ℤ) (c : ι → ZMod (p*q))
    (hc : ∀ J ⊆ T, ∑ i ∈ J, y i ∈ W →
      |f J| ≤ M ∧ (f J : ZMod (p*q)) = ∑ i ∈ J, c i)
    (d : ℕ) (hp : p ≤ d) (F : G × ℤ → ZMod p) (hF : DiffDegree d F)
    (hT : d + (3 - finrank (ZMod p) W)*(p-1) < T.card) :
    ∑ J ∈ T.powerset, (if (∑ i ∈ J, y i) ∈ W then
      (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0 := by
  have hlt : W < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    rintro rfl
    rw [finrank_top, hd] at hw
    contradiction
  obtain ⟨l, hl, hle⟩ := W.exists_le_ker_of_lt_top hlt
  have heq : W = l.ker := by
    have := Submodule.finrank_lt (show l.ker ≠ ⊤ from mt LinearMap.ker_eq_top.mp hl)
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hiff (I : Finset ι) : ∑ i ∈ I, l (y i) = 0 ↔ ∑ i ∈ I, y i ∈ W := by
    rw [← map_sum, heq, LinearMap.mem_ker]
  have hne (i) (hi : i ∈ T) : l (y i) ≠ 0 := by
    intro h
    apply hy i hi
    rwa [heq, LinearMap.mem_ker]
  have hsize : 2*p-1 ≤ T.card := by rw [hw] at hT; omega
  obtain ⟨x, hx⟩ := line_lift (Nat.dvd_mul_right p q) hm he _ hne hsize c f
    (fun I hi hz => hc I hi ((hiff I).mp hz))
  exact linear_cancel W hd T y f x (fun I hi hz => hx I hi ((hiff I).mpr hz)) d F hF hT

/-- The high-degree plane case of the weighted cancellation proposition,
in ambient coordinates. The subspace has dimension one, so its quotient
has dimension two. -/
def PlaneCancellation (p q : ℕ) [Fact p.Prime] : Prop :=
  ∀ {ι : Type} (W : Submodule (ZMod p) (Space p)), finrank (ZMod p) W = 1 →
  ∀ (T : Finset ι), T.card ≤ 90*p →
  ∀ (y : ι → Space p), (∀ i ∈ T, y i ∉ W) →
  ∀ (f : Finset ι → ℤ) (c : ι → ZMod (p*q)),
    (∀ J ⊆ T, ∑ i ∈ J, y i ∈ W →
      |f J| ≤ ((15*weightLimit*p : ℕ) : ℤ) ∧ (f J : ZMod (p*q)) = ∑ i ∈ J, c i) →
  ∀ (d : ℕ), p ≤ d → ∀ (F : Space p × ℤ → ZMod p), DiffDegree d F →
    d + 2*(p-1) < T.card →
    ∑ J ∈ T.powerset, (if (∑ i ∈ J, y i) ∈ W then
      (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0

theorem high_of_plane (hq : 3000*weightLimit < q) (h : PlaneCancellation p q) :
    HighCancellation p q := by
  intro ι W hw T ht y hy f c hc d hp F hF hd
  have hdim : finrank (ZMod p) (Space p) = 3 := by simp [Space, finrank_prod]
  have hpos : finrank (ZMod p) W ≠ 0 := mt Submodule.finrank_eq_zero.mp hw
  have hlt : W ≠ ⊤ := by
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < T.card by omega)
    intro he
    exact hy i hi (he.symm ▸ Submodule.mem_top)
  have := Submodule.finrank_lt hlt
  by_cases h1 : finrank (ZMod p) W = 1
  · rw [h1] at hd
    exact h W h1 T ht y hy f c hc d hp F hF hd
  refine line_cancel W hdim (by omega) (M := ((15*weightLimit*p : ℕ) : ℤ))
    (by omega) ?_ T y hy f c hc d hp F hF hd
  have := Nat.mul_lt_mul_of_pos_right hq (Fact.out : p.Prime).pos
  rw [Nat.mul_assoc, Nat.mul_comm q] at this
  rw [Nat.mul_assoc]
  omega

end RankThree
