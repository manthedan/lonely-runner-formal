module

public import UniformCount.FirstTest
import Mathlib.Tactic.Linarith

/-! The dimension-zero stage of Groups §2 and Projection §§3–5.
The first row has bounded image index and bounded signed representatives
outside any prescribed positive fraction of the input. -/

public section
namespace UniformCount
open Finset

theorem first_projection (m L : ℕ) (hm : 1 ≤ m) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ p e : ℕ, p.Prime → B ≤ p^e →
      let n := p^e
      ∀ r : ℕ, (m+2)*n ≤ r → ∀ v : Fin r → ZMod n × ZMod n × ZMod n,
      (∀ t : Finset (Fin r), t.Nonempty → ∑ i ∈ t, v i = 0 → n < t.card) →
      ¬ Packs v univ m →
      ∃ S : Finset (Fin r), L*(r-S.card) ≤ r ∧
        ∃ f : ZMod n × ZMod n × ZMod n →+ ZMod n, n ≤ B * Nat.card f.range ∧
          ∀ i ∈ S, ∃ t : ℤ, f (v i) = t ∧ t.natAbs ≤ B := by
  obtain ⟨D,hD⟩ := subgroup_scale (1/2) (by norm_num)
  have hd : 0 < D := by
    by_contra! h
    rw [show D = 0 by omega, Nat.cast_zero, mul_zero] at hD
    norm_num at hD
  let J := D^3
  let A := 4*(m+2) + L
  let F := 2*A*J
  have hJ : 1 ≤ J := Nat.pow_pos hd
  have hA : 4*(m+2) ≤ A := Nat.le_add_right _ _
  have hF : 1 ≤ F := Nat.mul_pos (by omega) hJ
  obtain ⟨B,hB,ht⟩ := test_constants (J := J) hF
  refine ⟨B,hB,?_⟩
  intro p e hp hpn n r hr v hfree hpack
  have hn : 0 < n := pow_pos hp.pos _
  let : NeZero n := ⟨hn.ne'⟩
  let V := ZMod n × ZMod n × ZMod n
  have hcard : Nat.card V = n^3 := by
    simp only [V, Nat.card_prod, Nat.card_zmod]
    ring
  have hexp (x : V) : n • x = 0 := by
    change n • (x : ZMod n × ZMod n × ZMod n) = (0 : ZMod n × ZMod n × ZMod n)
    rcases x with ⟨x,y,z⟩
    exact Prod.ext (show n • x = 0 by simp [nsmul_eq_mul]) (Prod.ext
      (show n • y = 0 by simp [nsmul_eq_mul]) (show n • z = 0 by simp [nsmul_eq_mul]))
  obtain ⟨k,C,u,hk,hk',hc,hu,hC,hscale⟩ := ht n hpn
  have dense (U : Finset (Fin r)) (hloss : A*(r-U.card) ≤ r)
      (K : AddSubgroup V) (hsub : ∀ i ∈ U, v i ∈ K) : n^3 < J*Nat.card K := by
    have hnp : ¬ Packs v U m := by
      rintro ⟨E,he,h⟩
      exact hpack ⟨E,he,fun i => ⟨subset_univ _,(h i).2⟩⟩
    exact (subgroup_density hp rfl (by norm_num : (0:ℝ) < 1/2) hD K v U hsub hm hnp).2
      (retained_mass hn hr hA hloss)
  suffices aux : ∀ j ≤ J, ∀ (H : AddSubgroup V) (S : Finset (Fin r)),
      J*Nat.card H ≤ j*n^3 → (∀ i ∈ S, v i ∈ H) → A*(r-S.card) ≤ r →
      F*(r-S.card) ≤ 2*(J-j)*r →
      ∃ U : Finset (Fin r), L*(r-U.card) ≤ r ∧
        ∃ f : V →+ ZMod n, n ≤ B * Nat.card f.range ∧
          ∀ i ∈ U, ∃ t : ℤ, f (v i) = t ∧ t.natAbs ≤ B by
    exact aux J le_rfl ⊤ univ (by rw [AddSubgroup.card_top,hcard])
      (by simp) (by simp) (by simp)
  intro j hj
  induction j with
  | zero =>
    intro H S hh hs hsize _
    have := dense S hsize H hs
    omega
  | succ j ih =>
    intro H S hh hs hsize hcost
    have hlen := retained_mass hn hr hA hsize
    have hs' : 2*n ≤ S.card := by
      have h2 : 2*(n : ℝ) < S.card := by
        have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact_mod_cast h2.le
    have spend (U : Finset (Fin r)) (h : F*(S.card-U.card) ≤ 2*r) :=
      spend_credit hJ (show F = 2*A*J from rfl) hj hcost h (Nat.succ_pos j)
    have hH : Nat.card H ≤ n^3 := (Nat.card_le_card_of_injective H.subtype
      H.subtype_injective).trans hcard.le
    obtain ⟨U,hU,hsmall,halt⟩ := first_test hexp hJ hF hk hk' hc hu hC hscale v H hH S hs hs'
      (fun t _ => hfree t) (by
        intro T _ ht
        have hmul : F*(S.card-T.card) ≤ 2*r := by
          have hnr : n ≤ r := (Nat.le_mul_of_pos_left n (show 0 < m+2 by omega)).trans hr
          rw [mul_comm F]
          exact (Nat.mul_le_mul_right F (show S.card-T.card ≤ 4*k by omega)).trans (by omega)
        exact (dense T (spend T hmul).1 _ (fun i hi =>
          AddSubgroup.subset_closure (mem_image.mpr ⟨i,hi,rfl⟩))).le)
    obtain ⟨h₁,h₂⟩ := spend U (hsmall.trans (Nat.mul_le_mul_left 2 (by simpa using S.card_le_univ)))
    rcases halt with ⟨K,hK,hmem⟩ | hrow
    · have hle := dense U h₁ K hmem
      have hmul := Nat.mul_le_mul_left J hK
      rw [mul_left_comm] at hmul
      rw [Nat.succ_mul] at hh
      exact ih (by omega) K U (by omega) hmem h₁ h₂
    · exact ⟨U,(Nat.mul_le_mul_right _ (show L ≤ A by unfold A; omega)).trans h₁,hrow⟩

end UniformCount
