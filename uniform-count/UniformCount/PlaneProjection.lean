module

public import UniformCount.SecondProjection
import UniformCount.Composite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A two-row projection for the vector sequence alone. -/

public section
namespace UniformCount

theorem second_projection (m L : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ p e : ℕ, p.Prime → B ≤ p^e →
      let n := p^e
      ∀ r : ℕ, (m+2+ε)*n < (r : ℝ) → ∀ v : Fin r → ZMod n × ZMod n × ZMod n,
      (∀ t : Finset (Fin r), t.Nonempty → ∑ i ∈ t, v i = 0 → (1+ε/2)*n < (t.card : ℝ)) →
      ¬ Packs v Finset.univ m →
      ∃ S : Finset (Fin r), L*(r-S.card) ≤ n ∧
        ∃ f g : ZMod n × ZMod n × ZMod n →+ ZMod n, Nat.card (f.prod g).ker ≤ B*n ∧
          ∀ i ∈ S, ∃ x y : ℤ, f (v i) = x ∧ g (v i) = y ∧ x.natAbs ≤ B ∧ y.natAbs ≤ B := by
  obtain ⟨a,ha⟩ := exists_nat_gt (5/ε)
  let A := a + 3*L + 1
  have hA : 0 < A := Nat.succ_pos _
  have hεA : 5 ≤ ε*(A:ℝ) := by
    have h : (a:ℝ) ≤ A := Nat.cast_le.mpr (by unfold A; omega)
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp ha).le.trans (mul_le_mul_of_nonneg_right h hε.le)
  let X := 2*adBound 3
  have hX : 0 < X := by decide
  obtain ⟨B,hB,hrow⟩ := first_projection m (X*A) hm
  obtain ⟨M,N,hM,hup⟩ := Row.upgrade m A B X hm hA hB
  refine ⟨B+M+N,by omega,?_⟩
  intro p e hp hn n r hr v hfree hpack
  have hn' : 0 < n := pow_pos hp.pos _
  have hsmall : 5*(↑(n/A) : ℝ) ≤ ε*n := by
    have h : (A:ℝ)*↑(n/A) ≤ n := by exact_mod_cast Nat.mul_div_le n A
    exact (mul_le_mul_of_nonneg_right hεA (Nat.cast_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hε.le)
  have hlen : (m+2)*n + 5*(n/A) ≤ r := by
    have h : ((m:ℝ)+2)*n + 5*↑(n/A) < r := by linarith
    exact_mod_cast h.le
  have hfree' (t : Finset (Fin r)) (ht : t.Nonempty) (hz : ∑ i ∈ t, v i = 0) :
      n+n/A < t.card := by
    have h : (n:ℝ)+↑(n/A) < t.card := by
      linarith [hfree t ht hz,Nat.cast_nonneg (α := ℝ) (n/A)]
    exact_mod_cast h
  have hx : r ≤ X*n := by
    by_contra! h
    obtain ⟨t,_,ht,hz⟩ := composite_zero hn' v Finset.univ (by simpa using h.le)
    have := hfree' t (Finset.card_pos.mp (by omega)) hz
    omega
  obtain ⟨S,hs,f,hf,ht⟩ := hrow p e hp (by omega) r ((Nat.le_add_right _ _).trans hlen) v
    (fun t hne hz => lt_of_le_of_lt (Nat.le_add_right _ _) (hfree' t hne hz)) hpack
  have loss : r ≤ S.card+n/A := by
    have h := hs.trans hx
    rw [Nat.mul_assoc] at h
    have := (Nat.le_div_iff_mul_le hA).mpr (by
      rw [mul_comm]; exact Nat.le_of_mul_le_mul_left h hX : (r-S.card)*A ≤ n)
    omega
  obtain ⟨U,_,hu,g,hg,l,hl,hval⟩ := hup p e hp (by omega) r hlen hx v hfree' hpack S loss f hf ht
  change r ≤ U.card + 3*(n/A) at hu
  refine ⟨U,?_,g,l,hl.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
  · apply (Nat.mul_le_mul_left L (show r-U.card ≤ 3*(n/A) by omega)).trans
    rw [← mul_assoc,mul_comm L]
    exact (Nat.mul_le_mul_right _ (show 3*L ≤ A by unfold A; omega)).trans (Nat.mul_div_le ..)
  intro i hi
  obtain ⟨x,hx,hx'⟩ := hg i hi
  obtain ⟨y,hy,hy'⟩ := hval i hi
  exact ⟨x,y,hx,hy,by omega,by omega⟩

end UniformCount
