module

public import CoprimeThirds.CountCover
public import CoprimeThirds.EndpointUpper

/-!
# Transfer of sparse upper bounds to normal covers

The number of exceptional ordered pairs is bounded by 54 n √n,
uniformly over all normal covers. In particular a minimum cover gives
a set of missing sizes to which the unrestricted sparse bound applies.
-/

@[expose] public section
namespace CoprimeThirds

open Finset Filter CoverLower

lemma eventually_sqrt_cost (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (54:ℝ) * n.sqrt * n ≤ δ * n^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (54/δ)
  filter_upwards [eventually_ge_atTop (k*k)] with n hn
  have hk' : (k : ℝ) ≤ n.sqrt := by exact_mod_cast Nat.le_sqrt.mpr hn
  have hs : (54:ℝ) ≤ δ * n.sqrt := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hk.le.trans hk')
  have hr : (n.sqrt : ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  have ht : (54:ℝ) * n.sqrt ≤ δ * n := calc
    _ ≤ δ * n.sqrt * n.sqrt := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ δ * n := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr hd.le
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

/-- Sparsity holds for every sufficiently large odd degree, without
a divisibility hypothesis on the order. -/
theorem gamma_sparse (classification : PrimitiveTypes) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Odd n →
      ∃ A : Finset (ZMod n), Symmetric A ∧ 0 ∉ A ∧ n + 1 ≤ #A + 2*gamma n ∧
        Restricted A ∧ ((triples A).card : ℝ) ≤ δ * n^2 := by
  filter_upwards [eventually_gt_atTop 36, eventually_sqrt_cost δ hd] with n hn hc
  intro ho
  let : NeZero n := ⟨ho.pos.ne'⟩
  obtain ⟨A,hs,hz,hγ,hr,ht⟩ := minimum_sparse classification hn ho
  refine ⟨A,hs,hz,hγ,hr,le_trans ?_ hc⟩
  exact_mod_cast ht

/-- Uniform lower estimate before specializing to the two additive
patterns. -/
theorem gamma_asymptotic_lower (classification : PrimitiveTypes) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Odd n → 3 ∣ n →
      (n:ℝ) + 1 ≤ bound n + 2 * gamma n + ε * n := by
  obtain ⟨δ,hd,hupper⟩ := Rank.sparse_upper ε he
  filter_upwards [gamma_sparse classification δ hd] with n hc
  intro ho h3
  let : NeZero n := ⟨ho.pos.ne'⟩
  obtain ⟨A,_,_,hγ,_,ht⟩ := hc ho
  have hu := hupper n ho h3 A ht
  have hγ' : (n:ℝ) + 1 ≤ #A + 2 * (gamma n : ℝ) := by exact_mod_cast hγ
  linarith only [hu,hγ']

end CoprimeThirds
