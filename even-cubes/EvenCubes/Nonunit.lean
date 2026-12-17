module

public import EvenCubes.Order

/-! # The two level sets in §3

We work in the ambient cyclic group. A nonempty difference set in the
kernel of reduction has its periods in that kernel too. If the difference
set omits a point of the kernel, the index there is at least the chosen
lower bound for every prime divisor of the group order.
-/

@[expose] public section

namespace EvenCubes.Nonunit

open Finset Kneser
open scoped Pointwise

variable {g p c : ℕ} [NeZero g] {U : Finset (ZMod g)} {f : ZMod g → ℝ}

/-- The kernel of reduction modulo `p` when `p ∣ g`. -/
def multiples (g p : ℕ) [NeZero g] : Finset (ZMod g) :=
  univ.filter fun i => p ∣ i.val

private theorem mem_multiples (hd : p ∣ g) (i : ZMod g) :
    i ∈ multiples g p ↔ ZMod.castHom hd (ZMod p) i = 0 := by
  rw [multiples, mem_filter, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff,
    and_iff_right (mem_univ _)]

private theorem multiples_card (hd : p ∣ g) [NeZero p] :
    g = p * #(multiples g p) := by
  let π := ZMod.castHom hd (ZMod p)
  have hπ (j : ZMod p) : π (j.val : ZMod g) = j := by
    simp [π]
  have hall : Set.MapsTo π ↑(univ : Finset (ZMod g)) ↑(univ : Finset (ZMod p)) :=
    fun _ _ => mem_univ _
  calc
    g = #(univ : Finset (ZMod g)) := by simp [ZMod.card]
    _ = ∑ j : ZMod p, #(univ.filter fun i => π i = j) := card_eq_sum_card_fiberwise hall
    _ = ∑ _ : ZMod p, #(multiples g p) := by
      refine sum_congr rfl fun j _ => card_nbij' (fun i => i - j.val) (fun i => i + j.val)
        (fun i hi => ?_) (fun i hi => ?_) (fun i _ => sub_add_cancel ..)
        (fun i _ => add_sub_cancel_right ..)
      · rw [mem_coe, mem_multiples hd]
        change π (i - j.val) = 0
        rw [map_sub, hπ, (mem_filter.mp hi).2, sub_self]
      · have hi' : π i = 0 := (mem_multiples hd _).mp hi
        exact mem_filter.mpr ⟨mem_univ _, by rw [map_add, hπ, hi', zero_add]⟩
    _ = p * #(multiples g p) := by simp [ZMod.card]

private theorem proper_period_bound (hd : p ∣ g) [NeZero p]
    (hc : ∀ r ∈ g.primeFactors, c ≤ r) {D : Finset (ZMod g)}
    (h0 : 0 ∈ D) (hs : D ⊂ multiples g p) :
    #(period D) * c ≤ #(multiples g p) := by
  have hsub : period D ⊆ D := fun i hi => by simpa using mem_period.mp hi 0 h0
  have hper : period D ⊆ period (multiples g p) := by
    intro i hi
    refine mem_period.mpr fun j hj => ?_
    rw [mem_multiples hd, map_add, (mem_multiples hd _).mp hj,
      (mem_multiples hd _).mp (hs.1 (hsub hi)), add_zero]
  obtain ⟨d, he⟩ := period_dvd hper
  have hlt := lt_of_le_of_lt (card_le_card hsub) (card_lt_card hs)
  have hne : d ≠ 1 := fun h => by rw [he, h, mul_one] at hlt; exact lt_irrefl _ hlt
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
  have hdg : d ∣ g := dvd_trans (dvd_trans (dvd_mul_left d #(period D))
    (dvd_of_eq he.symm)) (dvd_trans (dvd_mul_left _ _) (dvd_of_eq (multiples_card hd).symm))
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdg (NeZero.pos g)
  rw [he]
  exact Nat.mul_le_mul_left _ ((hc r (Nat.mem_primeFactors.mpr
    ⟨hr, hrd.trans hdg, NeZero.ne g⟩)).trans (Nat.le_of_dvd hd0 hrd))

private theorem dense_fiber (hd : p ∣ g) (hp : 5 ≤ p) [NeZero p]
    {W : Finset (ZMod g)} (hw : ∀ i ∈ W, ¬ p ∣ i.val) :
    ∃ A ⊆ W, #W ≤ (p - 1) * #A ∧ A + -A ⊆ multiples g p := by
  let π := ZMod.castHom hd (ZMod p)
  let V := (univ : Finset (ZMod p)).erase 0
  have hv : #V = p - 1 := by simp [V, ZMod.card]
  have hm : Set.MapsTo π ↑W ↑V := by
    intro i hi
    refine mem_erase.mpr ⟨fun he => hw i hi ?_, mem_univ _⟩
    exact (mem_filter.mp ((mem_multiples hd i).mpr he)).2
  obtain ⟨j, _, hj⟩ := exists_max_image V (fun j => #(W.filter fun i => π i = j))
    (card_pos.mp (by omega))
  refine ⟨W.filter fun i => π i = j, filter_subset _ _, ?_, ?_⟩
  · rw [card_eq_sum_card_fiberwise hm, ← hv, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hj
  · intro z hz
    obtain ⟨x, hx, w, hw, rfl⟩ := mem_add.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_neg.mp hw
    rw [mem_multiples hd]
    change π (x + -y) = 0
    rw [map_add, map_neg, (mem_filter.mp hx).2, (mem_filter.mp hy).2, add_neg_cancel]

private theorem difference_bound (hd : p ∣ g) [NeZero p]
    (hc : ∀ r ∈ g.primeFactors, c ≤ r) {A B : Finset (ZMod g)}
    (ha : A.Nonempty) (hb : B.Nonempty) (hs : A + -A ⊆ multiples g p)
    (ht : B ⊆ multiples g p) (hdj : Disjoint (A + -A) B) :
    ∃ k : ℕ, k * c ≤ #(multiples g p) ∧ 2 * #A + #B ≤ #(multiples g p) + k := by
  obtain ⟨x, hx⟩ := ha
  have hnx : -x ∈ -A := mem_neg.mpr ⟨x, hx, rfl⟩
  have hz : 0 ∈ A + -A := mem_add.mpr ⟨x, hx, -x, hnx, add_neg_cancel _⟩
  have hss : A + -A ⊂ multiples g p := by
    obtain ⟨y, hy⟩ := hb
    exact ⟨hs, fun h => disjoint_left.mp hdj (h (ht hy)) hy⟩
  refine ⟨_, proper_period_bound hd hc hz hss, ?_⟩
  have hsize : #(A + -A) + #B ≤ #(multiples g p) := by
    rw [← card_union_of_disjoint hdj]
    exact card_le_card (union_subset hs ht)
  have hk := kneser (show A.Nonempty from ⟨x,hx⟩) (show (-A).Nonempty from ⟨-x,hnx⟩)
  have h₁ := card_le_card (extend A (zero_period (A + -A)))
  have h₂ := card_le_card (extend (-A) (zero_period (A + -A)))
  rw [card_neg] at h₂
  omega

private theorem level_arithmetic {a b w G K P C : ℝ}
    (hp : 5 ≤ P) (hc : 0 < C) (hg : G = P * K) (hk : 0 ≤ K)
    (hw : w ≤ (P - 1) * a) (hw' : w ≤ 2 / 5 * G) (hb : b ≤ K)
    (hcase : a = 0 ∨ b = 0 ∨ ∃ k : ℝ, k * C ≤ K ∧ 2 * a + b ≤ K + k) :
    b + 2 * (1 / (P - 1)) * w ≤ (1 + 1 / C) * (1 / P) * G := by
  have hp' : 0 < P - 1 := by linarith
  have he : (1 + 1 / C) * (1 / P) * G = K + K / C := by
    rw [hg]
    have : 0 < P := by linarith
    field_simp
  rw [he, show 2 * (1 / (P - 1)) * w = 2 * (w / (P - 1)) by ring]
  have hwa : w / (P - 1) ≤ a := (div_le_iff₀ hp').mpr (by rwa [mul_comm])
  have hkc : 0 ≤ K / C := div_nonneg hk hc.le
  rcases hcase with ha | hb' | ⟨k, hk', hab⟩
  · linarith
  · have hlo : w / (P - 1) ≤ K / 2 := by
      rw [div_le_iff₀ hp']
      rw [hg] at hw'
      nlinarith [mul_le_mul_of_nonneg_right hp hk]
    linarith
  · linarith [(le_div_iff₀ hc).mpr hk']

/-- Equation (8), multiplied by the size of the subgroup. Here `c` can be
any positive lower bound for the prime factors of `g`. -/
theorem level_bound (hd : p ∣ g) (hp : 5 ≤ p)
    (hc0 : 0 < c) (hc : ∀ r ∈ g.primeFactors, c ≤ r)
    (hu : ∀ i ∈ U, ¬ p ∣ i.val)
    (hsym : ∀ i, f (-i) = f i)
    (htriple : ∀ i ∈ U, ∀ j, 0 < f i → 0 < f j → 0 < f (i+j) →
      f i + f j + f (i+j) ≤ 1)
    (hs : (#(U.filter fun i => 0 < f i) : ℝ) ≤ 2 / 5 * g)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) :
    (#((multiples g p).filter fun i => 1 - 2*t < f i) : ℝ) +
      2 * (1 / ((p : ℝ) - 1)) * #(U.filter fun i => t < f i) ≤
        (1 + 1 / (c : ℝ)) * (1 / (p : ℝ)) * g := by
  have : NeZero p := ⟨by omega⟩
  let W := U.filter fun i => t < f i
  let B := (multiples g p).filter fun i => 1 - 2*t < f i
  obtain ⟨A, ha, hw, hsA⟩ := dense_fiber hd hp (W := W)
    (fun i hi => hu i (mem_filter.mp hi).1)
  have hb : B ⊆ multiples g p := filter_subset _ _
  refine level_arithmetic (a := #A) (K := #(multiples g p)) (by exact_mod_cast hp)
    (by exact_mod_cast hc0) (by exact_mod_cast multiples_card hd) (by positivity)
    ?_ ?_ (by exact_mod_cast card_le_card hb) ?_
  · have := Nat.cast_le (α := ℝ) |>.mpr hw
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at this
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hs
    exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, ht.trans (mem_filter.mp hi).2⟩
  rcases A.eq_empty_or_nonempty with hA | hA
  · left; simp [hA]
  right
  rcases B.eq_empty_or_nonempty with hB | hB
  · left
    change (#B : ℝ) = 0
    simp [hB]
  right
  have hdj : Disjoint (A + -A) B := by
    refine disjoint_left.mpr fun z hz hzb => ?_
    obtain ⟨x, hx, w, hw, rfl⟩ := mem_add.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_neg.mp hw
    obtain ⟨hxu, hxt⟩ := mem_filter.mp (ha hx)
    have hyt : t < f (-y) := (hsym y).symm ▸ (mem_filter.mp (ha hy)).2
    have hzt := (mem_filter.mp hzb).2
    have := htriple x hxu (-y) (ht.trans hxt) (ht.trans hyt) (by linarith)
    linarith
  obtain ⟨k,hk,hk'⟩ := difference_bound hd hc hA hB hsA hb hdj
  exact ⟨k, by exact_mod_cast hk, by exact_mod_cast hk'⟩

end EvenCubes.Nonunit
