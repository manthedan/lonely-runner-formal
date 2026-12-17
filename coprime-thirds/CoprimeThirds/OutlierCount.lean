module

public import CoprimeThirds.CountCover
public import CoprimeThirds.OutlierCountDivisors
public import CoprimeThirds.OutlierCountPrimitive

/-! # Exceptional companions of an outlying length

The prohibited progression rules out the imprimitive case in which
x is singled out. If y or z is singled out then its complement is a
product of a divisor of n and a divisor of x.
-/

@[expose] public section
namespace CoprimeThirds.CoverLower
open Finset Filter

variable {n x y z : ℕ} {A : Finset (ZMod n)}

def groupedOptions (n x : ℕ) : Finset ℕ :=
  let D := n.divisors ×ˢ x.divisors
  D.image (fun d => n-d.1*d.2) ∪ D.image (fun d => d.1*d.2-x)

lemma groupedOptions_bound (n x : ℕ) :
    #(groupedOptions n x) ≤ 2*(#n.divisors * #x.divisors) := by
  rw [two_mul,← card_product]
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

lemma groupedOptions_mem (hx : 0 < x) (hs : x+y+z = n)
    (hl : ¬ (n-x)/(n.gcd x) ∣ y) (ht : Grouped n {x,y,z}) :
    y ∈ groupedOptions n x := by
  obtain ⟨c,u,v,b,he,_,_,hn,hc,hu,hv⟩ := ht
  have hd := Nat.dvd_sub hn hc
  have hsum : c+u+v = n := by
    have hh := congrArg Multiset.sum he
    simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton] at hh
    omega
  have hmem (ht : (n-c)/b ∣ x) (heq : y=c ∨ z=c) : y ∈ groupedOptions n x := by
    have hp : (b,(n-c)/b) ∈ n.divisors ×ˢ x.divisors := mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hn,by omega⟩,Nat.mem_divisors.mpr ⟨ht,hx.ne'⟩⟩
    rcases heq with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨_,hp,by
        change n-b*((n-c)/b)=y
        rw [Nat.mul_div_cancel' hd]
        omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,hp,by
        change b*((n-c)/b)-x=y
        rw [Nat.mul_div_cancel' hd]
        omega⟩)
  rcases three_positions he with ⟨h,hy⟩|⟨h,hy⟩|⟨h,hy⟩
  · subst c
    have hdiv : (n-x)/(n.gcd x) ∣ (n-x)/b := Nat.div_dvd_div_left
      (Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)) (Nat.dvd_gcd hn hc)
    exact False.elim (hl (hdiv.trans (hy.elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv))))
  · exact hmem (h.symm ▸ hu) (by omega)
  · exact hmem (h.symm ▸ hv) (by omega)

/-- The exceptional companions are independent of the cover. -/
def outlierOptions (n x : ℕ) := groupedOptions n x ∪ primitiveOptions n x

def outlierCost (n : ℕ) := 10 * maxDivisors n ^ 2

theorem outlierOptions_bound (hn : 0 < n) (hx : x ≤ n) :
    #(outlierOptions n x) ≤ outlierCost n := by
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (groupedOptions_bound n x) (primitiveOptions_bound n x)).trans
  have hd := one_le_maxDivisors hn
  have h₁ := Nat.mul_le_mul (le_maxDivisors (le_refl n)) (le_maxDivisors hx)
  have h₂ := le_maxDivisors (Nat.sub_le n 1)
  unfold outlierCost
  nlinarith

theorem Restricted.outlier_mem (hr : Restricted A) (hx : 0 < x) (hn : 1 < n)
    (hs : x+y+z = n) (hax : (x : ZMod n) ∈ A) (hay : (y : ZMod n) ∈ A)
    (haz : (z : ZMod n) ∈ A) (hc : Nat.Coprime (x.gcd y) n)
    (hl : ¬ (n-x)/(n.gcd x) ∣ y) : y ∈ outlierOptions n x :=
  mem_union.mpr ((hr x y z hs hax hay haz hc).imp
    (groupedOptions_mem hx hs hl) (primitiveOptions_mem hn hs))

theorem Restricted.outlier_bound (hr : Restricted A) (hx : 0 < x) (hn : 1 < n)
    (hxn : x ≤ n) (hax : (x : ZMod n) ∈ A) (Y : Finset ℕ)
    (hy : ∀ y ∈ Y, ∃ z, x+y+z = n ∧ (y : ZMod n) ∈ A ∧ (z : ZMod n) ∈ A ∧
      Nat.Coprime (x.gcd y) n ∧ ¬ (n-x)/(n.gcd x) ∣ y) : #Y ≤ outlierCost n := by
  apply le_trans _ (outlierOptions_bound (by omega) hxn)
  apply card_le_card
  intro y h
  obtain ⟨z,hs,hay,haz,hc,hl⟩ := hy y h
  exact hr.outlier_mem hx hn hs hax hay haz hc hl

theorem outlierCost_power (k : ℕ) (hk : k ≠ 0) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, outlierCost n ^ k ≤ C*n := by
  obtain ⟨C,hC,h⟩ := maxDivisors_power (2*k) (by positivity)
  refine ⟨10^k*C,Nat.one_le_iff_ne_zero.mpr (by positivity),fun n => ?_⟩
  rw [outlierCost,mul_pow,← pow_mul,mul_assoc]
  exact Nat.mul_le_mul_left _ (h n)

/-- The square of the exceptional count is uniformly sublinear. -/
theorem outlierCost_sq (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (outlierCost n : ℝ)^2 ≤ ε * n := by
  obtain ⟨C,_,h⟩ := outlierCost_power 4 (by decide)
  obtain ⟨m,hm⟩ := exists_nat_gt ((C:ℝ)/ε^2)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hv : (C:ℝ) ≤ (n:ℝ)*ε^2 :=
    (div_le_iff₀ (by positivity)).mp (hm.le.trans (Nat.cast_le.mpr hn))
  have hp : (outlierCost n:ℝ)^4 ≤ C*(n:ℝ) := by exact_mod_cast h n
  have hs : ((outlierCost n:ℝ)^2)^2 ≤ (ε*n)^2 :=
    calc
      _ = (outlierCost n:ℝ)^4 := by ring
      _ ≤ C*(n:ℝ) := hp
      _ ≤ (n:ℝ)*ε^2*n := mul_le_mul_of_nonneg_right hv (by positivity)
      _ = (ε*n)^2 := by ring
  exact le_of_sq_le_sq hs (by positivity)

theorem outlierCost_sqrt (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (outlierCost n : ℝ) ≤ ε * Real.sqrt n := by
  filter_upwards [outlierCost_sq (ε^2) (by positivity)] with n hn
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow,Real.sq_sqrt (by positivity)]

end CoprimeThirds.CoverLower
