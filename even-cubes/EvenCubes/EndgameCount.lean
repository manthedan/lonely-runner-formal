module

public import EvenCubes.Exclusion
public import EvenCubes.IntegralMass

/-! # Counting midpoints by full periods

Take the short intervals to be blocks of length 6M, fixed as the degree
tends to infinity. For each excluded residue the number of possible blocks
is bounded by its own cutoff divided by 6M, plus one. There are at most
two candidate positions per block, even if the direction is reversed.
-/

@[expose] public section
namespace EvenCubes.Midpoint
open Finset Reciprocal

variable {n L M : ℕ} {A B S : Finset ℕ}

def oriented (D : ℕ → Bool) (n M y : ℕ) : ℕ :=
  if D (y / (6*M)) then y else n-y

lemma select_direction {h : ℝ} (hex : Excludes n L A B h) (h3 : 3 ∣ n) (hM : 0 < M)
    (hsize : (6:ℝ)*M ≤ h*n) :
    ∃ D : ℕ → Bool, ∀ y ∈ A \ B, y < n → y % 2 = 1 → ¬3 ∣ y →
      ¬Reciprocal.good L (oriented D n M y) := by
  have aux (k : ℕ) : ∃ d : Bool, ∀ y ∈ A \ B, y < n → y / (6*M) = k →
      y % 2 = 1 → ¬3 ∣ y → ¬Reciprocal.good L (if d then y else n-y) := by
    let a := min (6*M*k) n
    let b := min (6*M*(k+1)) n
    have hab : a ≤ b := min_le_min_right _ (Nat.mul_le_mul_left _ (by omega))
    have hdiff : b ≤ a + 6*M := by
      unfold a b
      rw [Nat.mul_succ]
      omega
    have hs : (b:ℝ)-a ≤ h*n := by
      have h' : (b:ℝ) ≤ a + 6*M := by exact_mod_cast hdiff
      linarith
    have hi (y : ℕ) (hy : y < n) (hk : y / (6*M) = k) : y ∈ Ico a b := by
      unfold a b
      rw [← hk]
      exact mem_Ico.mpr ⟨(min_le_left ..).trans (Nat.mul_div_le ..),
        lt_min (Nat.lt_mul_div_succ _ (by positivity)) hy⟩
    rcases hex a b hab (min_le_right ..) hs with h|h
    · exact ⟨true,fun y hy hlt hk => h y hy (hi y hlt hk)⟩
    · exact ⟨false,fun y hy hlt hk ho h3y => h y hy (hi y hlt hk) ho (by omega)⟩
  choose D hD using aux
  exact ⟨D,fun y hy hlt => hD _ y hy hlt rfl⟩

variable [NeZero M]

omit [NeZero M] in
private lemma one_position (hc : Nat.Coprime 6 M) (D : ℕ → Bool)
    {y z : ℕ} (hy : y ≤ n) (hz : z ≤ n) (hy2 : y % 2 = 1) (hz2 : z % 2 = 1)
    (hr : (oriented D n M y : ZMod M) = (oriented D n M z : ZMod M))
    (hk : y / (6*M) = z / (6*M)) (h3 : y % 3 = z % 3) :
    y = z := by
  have he : (y : ZMod M) = (z : ZMod M) := by
    unfold oriented at hr
    rw [hk] at hr
    by_cases hd : D (z / (6*M)) = true
    · simpa only [ite_eq_left hd] using hr
    simp only [ite_eq_right hd, Nat.cast_sub hy, Nat.cast_sub hz,sub_right_inj] at hr
    exact hr
  have hmod := (ZMod.natCast_eq_natCast_iff ..).mp he
  have h6 : y ≡ z [MOD 6] := by unfold Nat.ModEq; omega
  have heq := Nat.mod_lcm h6 hmod
  rw [hc.lcm_eq_mul] at heq
  have h := Nat.div_add_mod y (6*M)
  rw [hk, heq] at h
  exact h.symm.trans (Nat.div_add_mod ..)

private lemma count_row (hc : Nat.Coprime 6 M) (D : ℕ → Bool) (r : ZMod M)
    (hs : ∀ y ∈ S, y ≤ n ∧ y % 2 = 1 ∧ ¬3 ∣ y)
    {R : ℝ} (hR : 0 ≤ R)
    (hcut : ∀ y ∈ S, (oriented D n M y : ZMod M) = r → (y : ℝ) ≤ R) :
    3 * (M : ℝ) * #(S.filter fun y => (oriented D n M y : ZMod M) = r) ≤ R + 6*M := by
  have hm0 := NeZero.pos M
  let k := ⌊R / (6*(M:ℝ))⌋₊
  have hc' : #(S.filter fun y => (oriented D n M y : ZMod M) = r) ≤
      #(range (k+1) ×ˢ ({1,2} : Finset ℕ)) := by
    apply card_le_card_of_injOn (fun y => (y / (6*M),y % 3))
    · intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),?_⟩
      · rw [le_div_iff₀ (by positivity), mul_comm]
        refine le_trans ?_ (hcut y hy he)
        exact_mod_cast Nat.mul_div_le y (6*M)
      · have h := (hs y hy).2.2
        simp only [mem_insert,mem_singleton]
        omega
    intro y hy z hz he
    obtain ⟨hy,hyr⟩ := mem_filter.mp hy
    obtain ⟨hz,hzr⟩ := mem_filter.mp hz
    exact one_position hc D (hs y hy).1 (hs z hz).1 (hs y hy).2.1 (hs z hz).2.1
      (hyr.trans hzr.symm) (congrArg Prod.fst he) (congrArg Prod.snd he)
  rw [card_product,card_range,card_pair (by decide : (1 : ℕ) ≠ 2)] at hc'
  have hf : (k : ℝ) * (6*(M:ℝ)) ≤ R := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity))
  have ha := Nat.cast_le (α := ℝ) |>.mpr hc'
  push_cast at ha
  nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) M)]

theorem count_by_rows (hL : 23 ≤ L) (hM : ∀ p ∈ primes L, p^5 ∣ M) (hc : Nat.Coprime 6 M)
    (D : ℕ → Bool) (hs : ∀ y ∈ S, y ≤ n ∧ y % 2 = 1 ∧ ¬3 ∣ y)
    {C : ℝ} (hC : 0 ≤ C)
    (hbad : ∀ y ∈ S, ¬Reciprocal.good L (oriented D n M y : ZMod M).val)
    (hcut : ∀ y ∈ S, (y : ℝ) ≤ C * invR L (oriented D n M y : ZMod M).val) :
    (#S : ℝ) ≤ C / 12 + 2*M := by
  have hm0 := NeZero.pos M
  let T := univ.filter fun x : ZMod M => ¬Reciprocal.good L x.val
  let g := fun y => (oriented D n M y : ZMod M)
  have hm : Set.MapsTo g (S : Set ℕ) (T : Set (ZMod M)) :=
    fun y hy => mem_filter.mpr ⟨mem_univ _, hbad y hy⟩
  have row (r : ZMod M) (_ : r ∈ T) :
      3 * (M : ℝ) * #(S.filter fun y => g y = r) ≤ C * invR L r.val + 6*M := by
    have h0 : 1 ≤ (invR L r.val : ℝ) := by exact_mod_cast invR_ge_one L r.val
    apply count_row hc D r hs (mul_nonneg hC (by linarith))
    intro y hy he
    rw [← he]
    exact hcut y hy
  have h := sum_le_sum row
  rw [← mul_sum, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise hm, sum_add_distrib, ← mul_sum,
    sum_const,nsmul_eq_mul] at h
  have ht : (#T : ℝ) ≤ M := by exact_mod_cast ((card_le_univ T).trans_eq (ZMod.card M))
  have hi : (∑ x ∈ T, (invR L x.val : ℝ)) < 249/1000 * M := by
    have ht := (Rat.cast_lt (K := ℝ)).mpr (integral_mass hL hM)
    push_cast at ht
    exact ht
  apply le_of_mul_le_mul_left _ (show 0 < 3 * (M:ℝ) by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hi.le hC,
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) M)]

end EvenCubes.Midpoint
