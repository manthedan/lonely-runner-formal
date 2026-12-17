module

public import CoprimeThirds.DescentEquality
public import CoprimeThirds.Profile

/-! # The shape of an extremal profile at multiples of nine

The first mixed pair at the radical saturates Kneser's inequality.
Its period has index three inside a fiber. The nonzero member of
the pair fills just one coset of this period.
-/

@[expose] public section
namespace CoprimeThirds.Rank.Nine
open Finset Kneser
open scoped Pointwise

variable {n m : ℕ} [NeZero n] [NeZero m] {A : Finset (ZMod n)}

lemma tight_size (ho : Odd n) (hd : m ∣ n) {X Y : Finset (ZMod n)}
    (hx : X.Nonempty) (hy : Y.Nonempty)
    (hdis : Disjoint (X+Y) Y)
    (hi : ∀ x ∈ X, ZMod.castHom hd (ZMod m) x = 0)
    (hj : ∀ y ∈ Y, ZMod.castHom hd (ZMod m) y = 1)
    (he : 3*(#X + 2*#Y) = 4*(n/m)) : 3*#Y = n/m := by
  let f := ZMod.castHom hd (ZMod m)
  let T := univ.filter fun x => f x = 1
  let H := period (X+Y)
  have ht : #T = n/m := card_cast_fiber hd _
  have sub : X+Y ⊆ T := by
    refine add_subset_iff.mpr fun x h y h' => mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [map_add,hi _ h,hj _ h',zero_add]
  have hu := card_le_card (union_subset sub (show Y ⊆ T from
    fun _ h => mem_filter.mpr ⟨mem_univ _,hj _ h⟩))
  rw [card_union_of_disjoint hdis,ht] at hu
  obtain ⟨a,ha⟩ := add_nonempty.mpr ⟨hx,hy⟩
  have shift (x : ZMod n) (hx : x ∈ H) : a+x ∈ X+Y := mem_period.mp hx _ ha
  have hdv : #H ∣ n/m := by
    rw [← ht]
    apply period_dvd
    intro x hx
    have hf := (mem_filter.mp (sub (shift x hx))).2
    rw [map_add,(mem_filter.mp (sub ha)).2,add_eq_left] at hf
    refine mem_period.mpr fun b hb => mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [map_add,hf,add_zero,(mem_filter.mp hb).2]
  have hsize : #H ≤ #(X+Y) :=
    card_le_card_of_injOn (a+·) shift (add_right_injective a).injOn
  have hp := card_pos.mpr hx
  have hq := card_pos.mpr hy
  have hh : 3*#H ≤ n/m := by
    obtain ⟨t,ht'⟩ := hdv
    have ht2 : 1 < t := by
      by_contra! h
      have := Nat.mul_le_mul_left #H h
      rw [mul_one,← ht'] at this
      omega
    have hd' : t ∣ n := (show t ∣ n/m from ⟨#H,ht'.trans (mul_comm ..)⟩).trans
      (Nat.div_dvd_of_dvd hd)
    have ht3 : 3 ≤ t := by
      have := Nat.odd_iff.mp ho
      by_contra! h
      have heq : t = 2 := by omega
      rw [heq] at hd'
      omega
    rw [ht',mul_comm]
    exact Nat.mul_le_mul_left _ ht3
  have hk : #(X+H) + #(Y+H) ≤ #(X+Y) + #H := kneser hx hy
  have hx' : #X ≤ #(X+H) := card_le_card (extend _ (zero_period _))
  have hy' : #Y ≤ #(Y+H) := card_le_card (extend _ (zero_period _))
  have hv : #H ∣ #(Y+H) := dvd_thickening _ _
  obtain ⟨k,hk'⟩ := hv
  by_cases h2 : 2 ≤ k
  · have := Nat.mul_le_mul_left (#H) h2
    omega
  interval_cases k <;> omega

def Shape (A : Finset (ZMod n)) (hd : m ∣ n) (h3 : 3 ∣ m) : Prop :=
  ∀ i : ZMod m,
    (ZMod.castHom h3 (ZMod 3) i = 0 → 3 * #(fiber A hd i) = 2 * (n/m)) ∧
    (ZMod.castHom h3 (ZMod 3) i ≠ 0 → 3 * #(fiber A hd i) = n/m)

lemma profile (ho : Odd n) (hd : m ∣ n) (h3 : 3 ∣ m) (hn : 3 ∣ n)
    (hp : ∀ p ∈ n.primeFactors, p ∣ m) (hf : Free A)
    (hv : Valid 6 A hn) (he : 9*#A = 4*n)
    (hc : ∀ z, density A hd z = density A hn (ZMod.castHom h3 (ZMod 3) z)) :
    Shape A hd h3 ∧ ∀ i : ZMod 3, i ≠ 0 → 9*#(fiber A hn i) = n := by
  have hsum : density A hn 0 + density A hn 1 + density A hn (-1) = 1 + 2/6 := by
    rw [total, div_eq_iff (divisor_pos hn).ne']
    have h₁ : 3 * (↑(n/3 : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hn
    have h₂ : 9*(#A : ℝ) = 4*n := by exact_mod_cast he
    linarith
  obtain ⟨hbc,ha,hb,_,_⟩ := (terminal hn (by norm_num : (2:ℝ) ≤ 6) hv).2 hsum
  have h0 := hc 0
  have h1 := hc 1
  rw [map_zero] at h0
  rw [map_one] at h1
  have hne (i : ZMod m) (h : 0 < density A hd i) : (fiber A hd i).Nonempty := by
    apply card_pos.mp
    by_contra! hh
    rw [density, Nat.eq_zero_of_le_zero hh, Nat.cast_zero,zero_div] at h
    exact (lt_irrefl _) h
  have he' : 3*(#(fiber A hd 0) + 2*#(fiber A hd 1)) = 4*(n/m) := by
    have heq : 3*(density A hd 0 + 2*density A hd 1) = 4 := by linarith
    unfold density at heq
    have hpos := divisor_pos hd
    field_simp at heq
    exact_mod_cast (show 3*((#(fiber A hd 0) : ℝ) + 2*#(fiber A hd 1)) =
      4*(↑(n/m : ℕ) : ℝ) by linarith)
  have hm3 : 3 ≤ m := Nat.le_of_dvd (NeZero.pos m) h3
  have : Fact (1 < m) := ⟨by omega⟩
  have hdis := fiber_disjoint hd hp hf 0 1 (by simp [ZMod.val_one])
  rw [zero_add] at hdis
  have hsize := tight_size ho hd (hne 0 (by linarith)) (hne 1 (by linarith)) hdis
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2) he'
  have hb' : 3*density A hn 1 = 1 := by
    rw [← h1,density,← mul_div_assoc,div_eq_iff (divisor_pos hd).ne',one_mul]
    exact_mod_cast hsize
  have hunit (i : ZMod 3) (hi : i ≠ 0) : 3*density A hn i = 1 := by
    rcases (by decide : ∀ j : ZMod 3, j ≠ 0 → j = 1 ∨ j = -1) i hi with rfl|rfl <;> linarith
  constructor
  · intro i
    constructor
    · intro hi
      have h : 3*density A hd i = 2 := by rw [hc i,hi]; linarith
      rw [density,← mul_div_assoc,div_eq_iff (divisor_pos hd).ne'] at h
      exact_mod_cast h
    intro hi
    have h : 3*density A hd i = 1 := by rw [hc i]; exact hunit _ hi
    rw [density,← mul_div_assoc,div_eq_iff (divisor_pos hd).ne',one_mul] at h
    exact_mod_cast h
  intro i hi
  have h := hunit i hi
  rw [density,← mul_div_assoc,div_eq_iff (divisor_pos hn).ne',one_mul] at h
  have : 3*#(fiber A hn i) = n/3 := by exact_mod_cast h
  omega

end CoprimeThirds.Rank.Nine
