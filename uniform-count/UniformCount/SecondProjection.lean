module

public import UniformCount.RowBudget
public import UniformCount.FirstProjection
import UniformCount.Composite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The second projection uses vector zeros only. All estimates are uniform
in the prime and exponent, and the allowed loss is measured in units of n. -/

public section
namespace UniformCount
open Finset
namespace Row

theorem upgrade (m A B X : ℕ) (hm : 1 ≤ m) (hA : 0 < A) (hB : 2 ≤ B) :
    ∃ M N : ℕ, 2 ≤ M ∧ ∀ p e : ℕ, p.Prime → N ≤ p^e →
      let n := p^e
      ∀ r : ℕ, (m+2)*n + 5*(n/A) ≤ r → r ≤ X*n →
      ∀ v : Fin r → Cube n,
      (∀ t : Finset (Fin r), t.Nonempty → ∑ i ∈ t, v i = 0 → n+n/A < t.card) →
      ¬ Packs v univ m →
      ∀ S : Finset (Fin r), r ≤ S.card + n/A →
      ∀ f : Cube n →+ ZMod n, n ≤ B * Nat.card f.range →
        (∀ i ∈ S, ∃ z : ℤ, f (v i) = z ∧ z.natAbs ≤ B) →
        ∃ U ⊆ S, r ≤ U.card + 3*(n/A) ∧ ∃ g : Cube n →+ ZMod n,
          (∀ i ∈ U, ∃ t : ℤ, g (v i) = t ∧ t.natAbs ≤ M) ∧ Next v U g M := by
  let η : ℝ := 1 / (2*A)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨D,hD⟩ := subgroup_scale η hη
  have hpos : 0 < D := by
    by_contra! h
    rw [show D = 0 by omega,Nat.cast_zero,mul_zero] at hD
    norm_num at hD
  let J := D^3*B^3
  have hJ : 1 ≤ J := Nat.mul_pos (Nat.pow_pos hpos) (Nat.pow_pos (by omega))
  obtain ⟨R,N,hN⟩ := constants A B J X hA
  refine ⟨height B R,N+A+D^3*B+1,by unfold height; omega,?_⟩
  intro p e hp hn n r hr hr' v hfree hpack S hs f hf hv
  have hn' : 0 < n := pow_pos hp.pos _
  let : NeZero n := ⟨hn'.ne'⟩
  have hlarge : N+A+D^3*B+1 ≤ n := hn
  obtain ⟨t,k,C,u,L,hk,hk',hc,hu,hC,hR,hL,hcost,htn,hprune,hiter,hshort,hfloor⟩ :=
    hN n (by omega)
  have hd : η * n ≤ (↑(n/A) : ℝ) := by
    have h : n < (n/A+1)*A := (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_self _)
    have h' := Nat.le_mul_of_pos_left A (Nat.div_pos (by omega : A ≤ n) hA)
    rw [Nat.add_mul,one_mul] at h
    have h'' : (n:ℝ) ≤ (↑(n/A):ℝ)*(2*A) := by
      exact_mod_cast (show n ≤ n/A*(2*A) by nlinarith)
    unfold η
    rw [one_div,inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr h''
  have dense (T : Finset (Fin r)) (ht : (m+1)*n+n/A < T.card)
      (K : AddSubgroup (Cube n)) (hsub : ∀ i ∈ T, v i ∈ K) :
      n^3 < D^3 * Nat.card K := by
    have hnp : ¬ Packs v T m := by
      rintro ⟨E,he,h⟩
      exact hpack ⟨E,he,fun i => ⟨subset_univ _,(h i).2⟩⟩
    apply (subgroup_density hp (show n = p^e from rfl) hη hD K v T hsub hm hnp).2
    have h : ((m:ℝ)+1)*n + ↑(n/A) < T.card := by exact_mod_cast ht
    linarith
  have off (T : Finset (Fin r)) (g : Cube n →+ ZMod n) (z : Fin r → ℤ)
      (hg : g.ker = f.ker) (hz : ∀ i ∈ T, g (v i) = z i) (ht : r ≤ T.card + 3*(n/A)) :
      n+n/A ≤ (T.filter fun i => z i ≠ 0).card := by
    have hzero : (T.filter fun i => z i = 0).card ≤ (m+1)*n+n/A := by
      by_contra! h
      have hbig := dense _ h f.ker (by
        intro i hi
        obtain ⟨hi,hz'⟩ := mem_filter.mp hi
        rw [← hg,AddMonoidHom.mem_ker,hz i hi,hz',Int.cast_zero])
      have hsmall := Nat.mul_le_mul_right (n^2) (show D^3*B ≤ n by omega)
      rw [mul_assoc (D^3),← pow_succ'] at hsmall
      exact hbig.not_ge ((Nat.mul_le_mul_left _ (first_size f hf)).trans hsmall)
    have := card_filter_add_card_filter_not (s := T) (fun i => z i = 0)
    rw [Nat.add_mul] at hr hzero
    change n+n/A ≤ (T.filter fun i => ¬z i = 0).card
    omega
  have ex (i) : ∃ z : ℤ, i ∈ S → f (v i) = z ∧ z.natAbs ≤ B := by
    by_cases hi : i ∈ S
    · obtain ⟨z,hz⟩ := hv i hi; exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose y hy using ex
  obtain ⟨T,hT,hsize,hth⟩ := prune (y := y) (S := S) (B := B)
    (fun i hi => (hy i hi).2) (cutoff B J t)
  have hvT (i) (hi : i ∈ T) := (hy i (hT hi)).1
  obtain ⟨g,z,w,hg,hz,hval,hth',hw,hw',hpiv,hmin⟩ :=
    orientation f (y := y) (fun i hi => (hy i (hT hi)).2) hvT hth
      (card_pos.mp (hn'.trans_le ((Nat.le_add_right _ _).trans (off T f y rfl hvT (by omega)))))
  have hf' : n ≤ B * Nat.card g.range := by
    have he : Nat.card g.range = Nat.card f.range := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card g.ker from Nat.card_pos)
      rw [AddSubgroup.card_ker_mul_card_range,hg,AddSubgroup.card_ker_mul_card_range]
    rwa [he]
  have hT' : T.card ≤ X*n := (show T.card ≤ r by simpa using T.card_le_univ).trans hr'
  obtain ⟨U,hU,hl,hnext⟩ := iterate (y := z) (v := v) g hf' hw hw' hz hmin hval hJ hk hk' hc hu hC hR
    hL ((Nat.mul_le_mul_right _ hT').trans hcost) htn
    (fun R _ hne hzero => by have := hfree R hne hzero; omega) hpiv hth' (by
      intro U hU hl
      have hlen : r ≤ U.card+3*(n/A) := by omega
      refine ⟨?_,?_⟩
      · have := off U g z hg (fun i hi => hval i (hU hi)) hlen
        have := Nat.mul_le_mul_left (2*B+1) hw'
        omega
      intro K hK
      obtain ⟨b,hb⟩ := hK
      apply volume hw hw' K b hb
      apply dense U _ _ (fun i hi => AddSubgroup.subset_closure (mem_image_of_mem v hi))
      rw [Nat.add_mul] at hr ⊢
      have := Nat.div_pos (show A ≤ n by omega) hA
      omega)
  refine ⟨U,hU.trans hT,by omega,g,?_,hnext⟩
  intro i hi
  exact ⟨_,hval i (hU hi),(hz i (hU hi)).trans (by unfold height; omega)⟩

end Row
end UniformCount
