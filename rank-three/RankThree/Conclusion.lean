module

public import RankThree.PlaneCases
public import RankThree.ScaledLift
public import RankThree.LargeBalanced
public import RankThree.Digit
public import RankThree.PlaneLinear

/-! Remove every factor of p in the common denominator, then use the
resulting cancellation in the outside plane. -/
public section
namespace RankThree
open Finset Module
open scoped Classical

theorem Balanced.kill {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) G] {S : Finset ι} {y : ι → G}
    (h : Balanced p S y) (x : ι → ℤ)
    (hz : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → (p:ℤ)^2 ∣ ∑ i ∈ I, x i) :
    ∀ i ∈ S, (x i : ZMod p) = 0 := by
  have hv (I : Finset ι) (hi : I ⊆ S) (hy : ∑ i ∈ I, y i = 0) :
      ∑ i ∈ I, (x i : ZMod p) = 0 := by
    obtain ⟨m,hm⟩ := hz I hi hy
    rw [← Int.cast_sum, hm]
    simp
  obtain ⟨a,ha⟩ := plane_linear h.dim S y h.nz h.size h.line (fun i => (x i : ZMod p)) hv
  exact no_digit h.dim S y h.nz h.size h.line a x ha hz

@[expose] def liftConstant : ℕ := max 1400 (100 * phaseBound (10^30))

@[expose] def boundFrom (C : ℕ) := C * (15*weightLimit) + 1

/-- A computable absolute cutoff. Its value need never be expanded. -/
@[expose] def cutoff : ℕ := boundFrom liftConstant

theorem uniform_lift_at : ∃ C : ℕ, C = liftConstant ∧ 1400 ≤ C ∧ ∀ {p q : ℕ} [Fact p.Prime], 1 ≤ q →
    ∀ M : ℤ, 0 ≤ M → (C:ℤ)*M < ((p*q : ℕ):ℤ) → ∀ N : ℕ, LiftAt p q N M := by
  obtain ⟨C,ec,_,hC⟩ := scaled_lift
  refine ⟨max 1400 C, congrArg (max 1400) ec, le_max_left _ _, ?_⟩
  clear ec
  intro p q hp hq M hm he N ι G _ _ _ _ S y h _ c f hf
  have hbound (a : ℕ) (ha : a ≤ max 1400 C) : (a:ℤ)*M < ((p*q : ℕ):ℤ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hm) he
  by_cases hs : S.card ≤ 90*p
  · obtain ⟨n,hn,x,hx⟩ := hC hq M hm (hbound C (le_max_right _ _)) S y h hs c f hf
    have : NeZero (p*q) := ⟨(Nat.mul_pos (Fact.out : p.Prime).pos (by omega : 0 < q)).ne'⟩
    let v (i) := ((c i).val : ℤ)
    have hc (I : Finset ι) (hi : I ⊆ S) (hz : ∑ i ∈ I, y i = 0) :
        (p : ℤ) ∣ f I - ∑ i ∈ I, v i := by
      have he : ((∑ i ∈ I, v i : ℤ) : ZMod (p*q)) = f I := by
        rw [Int.cast_sum, (hf I hi hz).2]
        simp [v]
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_right p q))
        ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he)
    obtain ⟨r,b,hr,hb⟩ := digit_descent S (fun I => ∑ i ∈ I, y i = 0) h.kill f v hc n hn x hx
    exact ⟨r,hr,b,hb⟩
  · obtain ⟨x,hx⟩ := h.large_lift (by omega) (Nat.dvd_mul_right p q) hm
      (hbound 56 (by omega)) c f hf
    exact ⟨1, Nat.coprime_one_left _, x, fun I hi hz => by simpa using hx I hi hz⟩

theorem rank_three_at_cutoff (p : ℕ) (hp : p.Prime) (q : ℕ) (hq : cutoff ≤ q) :
    davenport (ZMod p × ZMod p × ZMod (p*q)) = p*q + 2*p - 2 := by
  have := Fact.mk hp
  obtain ⟨C,ec,hC,h⟩ := uniform_lift_at
  have hqC : boundFrom C ≤ q := (congrArg boundFrom ec).le.trans hq
  clear ec hq
  unfold boundFrom at hqC
  have hlarge : 21000*weightLimit < q := by
    have := Nat.mul_le_mul_right (15 * weightLimit) hC
    rw [← Nat.mul_assoc] at this
    omega
  apply equality_of_cancellation (by omega)
  apply high_of_plane (by omega)
  apply plane_of_balanced hlarge
  unfold BalancedLifts
  refine h (by omega) _ (Int.natCast_nonneg _) ?_ (90*p)
  have hb := Nat.mul_lt_mul_of_pos_right (show C*(15*weightLimit) < q by omega) hp.pos
  rw [Nat.mul_assoc C, Nat.mul_comm q] at hb
  exact_mod_cast hb

theorem uniform_equality :
    ∃ Q : ℕ, ∀ p : ℕ, p.Prime → ∀ q : ℕ, Q ≤ q →
      davenport (ZMod p × ZMod p × ZMod (p*q)) = p*q + 2*p - 2 :=
  ⟨cutoff, rank_three_at_cutoff⟩

end RankThree
