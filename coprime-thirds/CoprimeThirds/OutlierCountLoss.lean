module

public import CoprimeThirds.OutlierCount

/-! # Losses in testing an outlier against the model

Each absent label spoils at most two tests. The remaining tests
belong to the exceptional set, whose cardinality is eventually
smaller than every fixed positive reciprocal power of the order.
-/

@[expose] public section
namespace CoprimeThirds.CoverLower
open Finset Filter

private lemma eventually_rpow {f : ℕ → ℕ} {k C : ℕ} (hk : 0 < k)
    (h : ∀ n : ℕ, f n ^ (2*k) ≤ C*n) :
    ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n:ℝ)^(1/(k:ℝ)) := by
  filter_upwards [eventually_ge_atTop C] with n hn
  have hf : f n ^ k ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,mul_comm k,sq n]
    exact (h n).trans (Nat.mul_le_mul_right _ hn)
  have he : (((f n:ℝ)^k) : ℝ) ≤ n := by exact_mod_cast hf
  have hpow := Real.rpow_le_rpow (by positivity) he (show 0 ≤ 1/(k:ℝ) by positivity)
  rwa [← Real.rpow_natCast_mul (by positivity),mul_one_div_cancel (by positivity : (k:ℝ) ≠ 0),
    Real.rpow_one] at hpow

theorem eventually_outlierCost_le (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, (outlierCost n : ℝ) ≤ (n:ℝ)^(1/(k:ℝ)) := by
  obtain ⟨_,_,h⟩ := outlierCost_power (2*k) (by positivity)
  exact eventually_rpow hk h

theorem eventually_maxDivisors_le (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, (maxDivisors n : ℝ) ≤ (n:ℝ)^(1/(k:ℝ)) := by
  obtain ⟨_,_,h⟩ := maxDivisors_power (2*k) (by positivity)
  exact eventually_rpow hk h

variable {n x : ℕ} {A S : Finset (ZMod n)}

theorem Restricted.outlier_loss (hr : Restricted A) (hx : 0 < x) (hn : 1 < n)
    (hxn : x ≤ n) (hax : (x : ZMod n) ∈ A) (Y : Finset ℕ)
    (hy : ∀ y ∈ Y, ∃ z, x+y+z = n ∧ (y : ZMod n) ∈ S ∧ (z : ZMod n) ∈ S ∧
      Nat.Coprime (x.gcd y) n ∧ ¬ (n-x)/(n.gcd x) ∣ y) :
    #Y ≤ 2 * #(S \ A) + outlierCost n := by
  let U := (S \ A).image ZMod.val
  let V := (S \ A).image (fun z => n-x-z.val)
  have hsub : Y ⊆ (U ∪ V) ∪ outlierOptions n x := by
    intro y h
    obtain ⟨z,hs,hsy,hsz,hc,hl⟩ := hy y h
    by_cases hay : (y : ZMod n) ∈ A
    · by_cases haz : (z : ZMod n) ∈ A
      · exact mem_union_right _ (hr.outlier_mem hx hn hs hax hay haz hc hl)
      · refine mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨_,mem_sdiff.mpr ⟨hsz,haz⟩,?_⟩))
        rw [ZMod.val_natCast_of_lt (by omega : z < n)]
        omega
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨_,mem_sdiff.mpr ⟨hsy,hay⟩,ZMod.val_natCast_of_lt (by omega)⟩))
  apply ((card_le_card hsub).trans (card_union_le ..)).trans
  rw [two_mul]
  exact Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
    (outlierOptions_bound (by omega) hxn)

theorem Restricted.outlier_interval (hr : Restricted A) (hx : 0 < x)
    (hxn : 2*x < n) (hax : (x : ZMod n) ∈ A) (Y : Finset ℕ)
    (hy : ∀ y ∈ Y, y < n-x ∧ (y : ZMod n) ∈ S ∧ ((n-x-y : ℕ) : ZMod n) ∈ S ∧
      Nat.Coprime y (n.gcd x) ∧ ¬ (n-x)/(n.gcd x) ∣ y) :
    #Y ≤ 2 * #(S \ A) + outlierCost n := by
  apply hr.outlier_loss hx (by omega) (by omega) hax Y
  intro y h
  obtain ⟨hlt,hsy,hsz,hc,hl⟩ := hy y h
  refine ⟨n-x-y,by omega,hsy,hsz,?_,hl⟩
  rwa [Nat.Coprime,Nat.gcd_comm x y,Nat.gcd_assoc,Nat.gcd_comm x n]

end CoprimeThirds.CoverLower
