module

public import RankThree.CommonCompletion
public import RankThree.LongLine
public import RankThree.ThinLine

/-! Separate the exceptional lines from the balanced case. In the quotient
by W, a line lifts to a plane containing W. The long-line argument applies
if at least 2p−1 terms lie on it. Otherwise a failure of balance means
there are at most 2p−2 terms outside it. -/

@[expose] public section
namespace RankThree
open Finset Module
open scoped Classical

/-- The remaining lifting property in a balanced quotient plane. -/
def LiftAt (p q N : ℕ) (M : ℤ) [Fact p.Prime] : Prop :=
  ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [Module (ZMod p) G]
    (S : Finset ι) (y : ι → G), Balanced p S y → S.card ≤ N →
  ∀ (c : ι → ZMod (p*q)) (f : Finset ι → ℤ),
    (∀ I ⊆ S, ∑ i ∈ I, y i = 0 →
      |f I| ≤ M ∧ (f I : ZMod (p*q)) = ∑ i ∈ I, c i) →
    ∃ r : ℕ, r.Coprime p ∧ ∃ x : ι → ℤ, ∀ I ⊆ S, ∑ i ∈ I, y i = 0 →
      (r:ℤ)*f I = ∑ i ∈ I, x i

def BalancedLifts (p q : ℕ) [Fact p.Prime] : Prop :=
  LiftAt p q (90*p) ((15*weightLimit*p : ℕ) : ℤ)

variable {p q : ℕ} [Fact p.Prime]

private theorem lift_quotient_line {G : Type} [AddCommGroup G] [Fintype G] [Module (ZMod p) G]
    (hd : finrank (ZMod p) G = 3)
    (W : Submodule (ZMod p) G) (hw : finrank (ZMod p) W = 1)
    (L : Submodule (ZMod p) (G ⧸ W)) (hl : finrank (ZMod p) L = 1) :
    W ≤ L.comap W.mkQ ∧ finrank (ZMod p) (L.comap W.mkQ) = 2 := by
  let V := L.comap W.mkQ
  have hi : W ≤ V := by
    have := LinearMap.ker_le_comap (p := L) W.mkQ
    rwa [Submodule.ker_mkQ] at this
  have he : V.map W.mkQ = L := Submodule.map_comap_eq_of_surjective W.mkQ_surjective L
  have h₁ : W < V := by
    refine lt_of_le_of_ne hi ?_
    intro h
    have hz : W.map W.mkQ = ⊥ := by
      apply eq_bot_iff.mpr
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
      exact (Submodule.Quotient.mk_eq_zero W).mpr hx
    rw [← h, hz] at he
    rw [← he, finrank_bot] at hl
    contradiction
  have h₂ : V ≠ ⊤ := by
    intro h
    rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr W.mkQ_surjective] at he
    rw [← he, finrank_top] at hl
    have := W.finrank_quotient_add_finrank
    omega
  have h₃ := Submodule.finrank_lt_finrank_of_lt h₁
  have h₄ := Submodule.finrank_lt h₂
  exact ⟨hi, show finrank (ZMod p) V = 2 by omega⟩

theorem plane_at {N : ℕ} {M : ℤ} (hm : 0 ≤ M) (he : 1400*M < ((p*q : ℕ) : ℤ))
    (h : LiftAt p q N M) :
    ∀ {ι : Type} (W : Submodule (ZMod p) (Space p)), finrank (ZMod p) W = 1 →
  ∀ (T : Finset ι), T.card ≤ N →
  ∀ (y : ι → Space p), (∀ i ∈ T, y i ∉ W) →
  ∀ (f : Finset ι → ℤ) (c : ι → ZMod (p*q)),
    (∀ J ⊆ T, ∑ i ∈ J, y i ∈ W →
      |f J| ≤ M ∧ (f J : ZMod (p*q)) = ∑ i ∈ J, c i) →
  ∀ (d : ℕ), p ≤ d → ∀ (F : Space p × ℤ → ZMod p), DiffDegree d F →
    d + 2*(p-1) < T.card →
    ∑ J ∈ T.powerset, (if (∑ i ∈ J, y i) ∈ W then
      (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0 := by
  classical
  intro ι W hw R hr y hy f c hc d hp F hF hdeg
  have hd : finrank (ZMod p) (Space p) = 3 := by simp [Space, finrank_prod]
  let z := fun i => W.mkQ (y i)
  have hdim : finrank (ZMod p) (Space p ⧸ W) = 2 := by
    have := W.finrank_quotient_add_finrank
    omega
  have hsize : 3*p-1 ≤ R.card := by omega
  have hzero (I : Finset ι) : ∑ i ∈ I, z i = 0 ↔ ∑ i ∈ I, y i ∈ W := by
    unfold z
    rw [← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  by_cases hl : ∀ L : Submodule (ZMod p) (Space p ⧸ W), finrank (ZMod p) L = 1 →
      (R.filter fun i => z i ∈ L).card ≤ 2*p-2 ∧ 2*p-1 ≤ (R.filter fun i => z i ∉ L).card
  · have hb : Balanced p R z := by
      refine ⟨hdim, ?_, hsize, hl⟩
      intro i hi
      exact fun e => hy i hi ((Submodule.Quotient.mk_eq_zero W).mp e)
    obtain ⟨r, hpr, x, hx⟩ := h R z hb hr c f
      (fun I hi hz => hc I hi ((hzero I).mp hz))
    exact local_cancel W hd R y f x r hpr
      (fun I hi hz => hx I hi ((hzero I).mpr hz)) d F hF (by rw [hw]; exact hdeg)
  push Not at hl
  obtain ⟨L, hL, hbad⟩ := hl
  let V := L.comap W.mkQ
  obtain ⟨hwv, hv⟩ := lift_quotient_line hd W hw L hL
  let S := R.filter fun i => z i ∈ L
  let T := R.filter fun i => z i ∉ L
  have hst : Disjoint S T := disjoint_filter_filter_not _ _ _
  have heq : S ∪ T = R := filter_union_filter_not_eq _ _
  have hinside (i) (hi : i ∈ S) : y i ∈ V ∧ y i ∉ W :=
    ⟨(mem_filter.mp hi).2, hy i (mem_filter.mp hi).1⟩
  have hout (i) (hi : i ∈ T) : y i ∉ V := (mem_filter.mp hi).2
  rw [← heq] at hdeg hc ⊢
  by_cases hs : 2*p-1 ≤ S.card
  · exact long_line W V hd hw hv hwv S T hst y hinside hout hs hm he f c hc d F hF hdeg
  have ht : T.card ≤ 2*p-2 := by
    have := hbad (by change S.card ≤ 2*p-2; omega)
    change T.card < 2*p-1 at this
    omega
  have hs' : p+1 ≤ S.card := by rw [card_union_of_disjoint hst] at hdeg; omega
  exact thin_line W V hd hw hv hwv S T hst y hinside hs' ht hm (by omega)
    f c hc d hp F hF hdeg

theorem plane_of_balanced (hq : 21000*weightLimit < q) (h : BalancedLifts p q) :
    PlaneCancellation p q := by
  let M := ((15*weightLimit*p : ℕ) : ℤ)
  have hm : 0 ≤ M := Int.natCast_nonneg _
  have he : 1400*M < ((p*q : ℕ) : ℤ) := by
    have := Nat.mul_lt_mul_of_pos_right hq (Fact.out : p.Prime).pos
    rw [Nat.mul_assoc, Nat.mul_comm q] at this
    unfold M
    rw [Nat.mul_assoc]
    omega
  intro ι W
  exact plane_at hm he h W

end RankThree
