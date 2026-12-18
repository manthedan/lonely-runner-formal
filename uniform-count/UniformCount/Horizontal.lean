module

public import UniformCount.FractionalPackets
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The last half-plane case. The class indexed by none combines the
zero columns. The other two kinds of classes point in opposite directions.
Their reaches are bounded separately by the common denominator R. -/

public section
namespace UniformCount
open Finset

theorem horizontal_of_cancel {I J P G W : Type} [DecidableEq P] [Fintype I] [Fintype J]
    [AddCommGroup G] [AddCommGroup W] {p k n B D : ℕ} (hp : p.Prime) (hn : n = p^k)
    {η : ℝ} (hη : 0 < η) (hD : (2 * 10^114 + 1 : ℝ) ≤ η * D) (hb : D^2 * B ≤ n)
    (a : P → G) (π : G →+ ZMod n × ZMod n × ZMod n) (H : AddSubgroup G)
    (hsmall : Nat.card (H.map π) ≤ B*n) (hinj : ∀ x ∈ H, π x = 0 → x = 0)
    (C : Option (I ⊕ J) → Finset P) (hd : Pairwise (Function.onFun Disjoint C))
    (v : P → W) (hcancel : ∀ T ⊆ univ.biUnion C, ∑ p ∈ T, v p = 0 → ∑ p ∈ T, a p ∈ H)
    (u : W) (x : I → ℕ) (y : J → ℕ) (hx : ∀ i, 0 < x i) (_hy : ∀ j, 0 < y j)
    (hz : ∀ t ∈ C none, v t = 0)
    (hpos : ∀ i, ∀ t ∈ C (some (.inl i)), v t = x i • u)
    (hneg : ∀ j, ∀ t ∈ C (some (.inr j)), v t = -(y j • u))
    (K R : ℝ) (s : I → ℝ) (t : J → ℝ) (hK : 0 ≤ K) (hR : 0 < R)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ j, 0 ≤ t j)
    (h0 : (n:ℝ)*K ≤ (C none).card)
    (hs' : ∀ i, (n:ℝ)*s i ≤ (C (some (.inl i))).card)
    (ht' : ∀ j, (n:ℝ)*t j ≤ (C (some (.inr j))).card)
    (hU : ∑ i, s i * x i ≤ R) (hV : ∑ j, t j * y j ≤ R)
    (hmass : (1+η)*n + (Fintype.card I : ℝ)*Fintype.card J + 1 <
      (n:ℝ)*(K + (∑ i, s i)*(∑ j, t j)/R)) :
    ∃ T ⊆ univ.biUnion C, T.Nonempty ∧ ∑ z ∈ T, a z = 0 := by
  classical
  let c : Option (I ⊕ J) → W
    | none => 0
    | some (.inl i) => x i • u
    | some (.inr j) => -(y j • u)
  let d : Option (I × J) → Option (I ⊕ J) → ℕ
    | none,none => 1
    | some (i,j),some (.inl l) => if i = l then y j else 0
    | some (i,j),some (.inr l) => if j = l then x i else 0
    | _,_ => 0
  let w : Option (I × J) → ℝ
    | none => K
    | some (i,j) => s i*t j/R
  apply fractional_packets_of_cancel hp hn hη hD hb a π H hsmall hinj C hd v hcancel c _ d _ _ w
  · rintro (_ | ⟨i,j⟩)
    · exact hK
    exact div_nonneg (mul_nonneg (hs i) (ht j)) hR.le
  · rintro (_ | (i | j))
    · simpa [Fintype.sum_option,w,d] using h0
    · apply le_trans _ (hs' i)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [Fintype.sum_option,Fintype.sum_prod_type]
      have eq (l : I) (j : J) :
          w (some (l,j)) * d (some (l,j)) (some (.inl i)) =
          if l = i then s l*(t j*y j)/R else 0 := by
        by_cases h : l = i <;> simp [w,d,h]; ring
      simp_rw [eq]
      rw [sum_comm]
      simp only [sum_ite_eq',mem_univ,ite_true,w,d,Nat.cast_zero,mul_zero,zero_add,
        ← sum_div,← mul_sum]
      exact (div_le_iff₀ hR).mpr (mul_le_mul_of_nonneg_left hV (hs i))
    · apply le_trans _ (ht' j)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [Fintype.sum_option,Fintype.sum_prod_type]
      have eq (i : I) (l : J) :
          w (some (i,l)) * d (some (i,l)) (some (.inr j)) =
          if l = j then t l*(s i*x i)/R else 0 := by
        by_cases h : l = j <;> simp [w,d,h]; ring
      simp_rw [eq]
      simp only [sum_ite_eq',mem_univ,ite_true,w,d,Nat.cast_zero,mul_zero,zero_add,
        ← sum_div,← mul_sum]
      exact (div_le_iff₀ hR).mpr (mul_le_mul_of_nonneg_left hU (ht j))
  · rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [w,← sum_div,← mul_sum,← sum_mul,Fintype.card_option,Fintype.card_prod,
      Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    linarith
  · rintro (_ | (i | j))
    · exact hz
    · exact hpos i
    exact hneg j
  · rintro (_ | ⟨i,j⟩)
    · exact ⟨none,by simp [d]⟩
    exact ⟨some (.inr j),by simpa [d] using hx i⟩
  · rintro (_ | ⟨i,j⟩)
    · simp [Fintype.sum_option,d,c]
    rw [Fintype.sum_option,Fintype.sum_sum_type]
    simp [d,c,ite_smul,smul_neg,← mul_smul,mul_comm]

theorem horizontal {I J P G W : Type} [DecidableEq P] [Fintype I] [Fintype J]
    [AddCommGroup G] [AddCommGroup W] {p k n B D : ℕ} (hp : p.Prime) (hn : n = p^k)
    {η : ℝ} (hη : 0 < η) (hD : (2 * 10^114 + 1 : ℝ) ≤ η * D) (hb : D^2 * B ≤ n)
    (a : P → G) (π : G →+ ZMod n × ZMod n × ZMod n) (q : G →+ W)
    (hsmall : Nat.card (q.ker.map π) ≤ B*n) (hinj : ∀ x ∈ q.ker, π x = 0 → x = 0)
    (C : Option (I ⊕ J) → Finset P) (hd : Pairwise (Function.onFun Disjoint C))
    (u : W) (x : I → ℕ) (y : J → ℕ) (hx : ∀ i, 0 < x i) (_hy : ∀ j, 0 < y j)
    (hz : ∀ t ∈ C none, q (a t) = 0)
    (hpos : ∀ i, ∀ t ∈ C (some (.inl i)), q (a t) = x i • u)
    (hneg : ∀ j, ∀ t ∈ C (some (.inr j)), q (a t) = -(y j • u))
    (K R : ℝ) (s : I → ℝ) (t : J → ℝ) (hK : 0 ≤ K) (hR : 0 < R)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ j, 0 ≤ t j)
    (h0 : (n:ℝ)*K ≤ (C none).card)
    (hs' : ∀ i, (n:ℝ)*s i ≤ (C (some (.inl i))).card)
    (ht' : ∀ j, (n:ℝ)*t j ≤ (C (some (.inr j))).card)
    (hU : ∑ i, s i * x i ≤ R) (hV : ∑ j, t j * y j ≤ R)
    (hmass : (1+η)*n + (Fintype.card I : ℝ)*Fintype.card J + 1 <
      (n:ℝ)*(K + (∑ i, s i)*(∑ j, t j)/R)) :
    ∃ T ⊆ univ.biUnion C, T.Nonempty ∧ ∑ z ∈ T, a z = 0 := by
  apply horizontal_of_cancel hp hn hη hD hb a π q.ker hsmall hinj C hd (q ∘ a) _ u x y hx _hy hz hpos hneg K R s t hK hR hs ht h0 hs' ht' hU hV hmass
  intro T _ hz'
  rw [AddMonoidHom.mem_ker,map_sum]
  exact hz'

end UniformCount
