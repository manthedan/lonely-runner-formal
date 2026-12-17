module

public import EvenCubes.Definitions

/-! # Counting primitive triples in links

Use the positive representatives of the cyclic group. A tested pair whose sum
is exactly the modulus cannot occur because the link omits zero.
-/

@[expose] public section

namespace EvenCubes

open Finset

/-- At the first summand x the modulus m is n − x. -/
def link (m : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Ioo 0 m).filter fun v => v ∈ A ∧ m - v ∈ A

/-- The third entry of an additive triple is determined by the ordered input pair. -/
def testedPairs (m d : ℕ) (Y : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Y ×ˢ Y).filter fun (v, w) => (v + w) % m ∈ Y ∧ Nat.Coprime (Nat.gcd v w) d

variable {m n d x v w : ℕ} {A Y : Finset ℕ}

theorem mem_link : v ∈ link m A ↔ (0 < v ∧ v < m) ∧ v ∈ A ∧ m - v ∈ A := by
  simp only [link, mem_filter, mem_Ioo]

theorem link_symmetric (m : ℕ) (A : Finset ℕ) : Symmetric m (link m A) := by
  intro v hv
  obtain ⟨⟨hv₀, hvm⟩, ha, hb⟩ := mem_link.mp hv
  refine ⟨hv₀, hvm, mem_link.mpr ⟨by omega, hb, ?_⟩⟩
  rwa [Nat.sub_sub_self hvm.le]

theorem mem_link_iff_add (hA : Symmetric n A) :
    v ∈ link (n - x) A ↔ v ∈ A ∧ v + x ∈ A := by
  rw [mem_link]
  constructor
  · rintro ⟨⟨_, hvm⟩, hv, hr⟩
    refine ⟨hv, ?_⟩
    rw [show v + x = n - (n - x - v) by omega]
    exact (hA _ hr).2.2
  · rintro ⟨hv, hsum⟩
    have := (hA _ hsum).2.1
    refine ⟨⟨(hA _ hv).1, by omega⟩, hv, ?_⟩
    rw [show n - x - v = n - (v + x) by omega]
    exact (hA _ hsum).2.2

theorem mem_testedPairs : (v, w) ∈ testedPairs m d Y ↔
    (v ∈ Y ∧ w ∈ Y) ∧ (v + w) % m ∈ Y ∧ Nat.Coprime (Nat.gcd v w) d := by
  simp only [testedPairs, mem_filter, mem_product]

private theorem coprime_reflect (hd : d ∣ m) (hv : v < m) (hw : w < m)
    (hc : Nat.Coprime (Nat.gcd v w) d) :
    Nat.Coprime (Nat.gcd (m - v) (m - w)) d := by
  rw [Nat.coprime_iff_gcd_eq_one] at hc ⊢
  apply Nat.dvd_one.mp
  rw [← hc]
  let k := Nat.gcd (Nat.gcd (m - v) (m - w)) d
  have hkd : k ∣ d := Nat.gcd_dvd_right _ _
  have hkm := hkd.trans hd
  obtain ⟨h₁, h₂⟩ := Nat.dvd_gcd_iff.mp
    (show k ∣ Nat.gcd (m - v) (m - w) from Nat.gcd_dvd_left _ _)
  exact Nat.dvd_gcd (Nat.dvd_gcd ((Nat.dvd_sub_iff_right hv.le hkm).mp h₁)
    ((Nat.dvd_sub_iff_right hw.le hkm).mp h₂)) hkd

private def reflectPair (m : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (m - p.1, m - p.2)

private theorem reflectPair_spec (hY : Symmetric m Y) (hd : d ∣ m)
    {p : ℕ × ℕ} (hp : p ∈ testedPairs m d Y) :
    reflectPair m p ∈ testedPairs m d Y ∧
    ((reflectPair m p).1 + (reflectPair m p).2 < m ↔ ¬ p.1 + p.2 < m) ∧
    reflectPair m (reflectPair m p) = p := by
  obtain ⟨v, w⟩ := p
  obtain ⟨⟨hv, hw⟩, hr, hc⟩ := mem_testedPairs.mp hp
  obtain ⟨hv₀, hvm, hv'⟩ := hY v hv
  obtain ⟨hw₀, hwm, hw'⟩ := hY w hw
  have hne : v + w ≠ m := by
    intro he
    rw [he, Nat.mod_self] at hr
    exact (lt_irrefl 0) (hY 0 hr).1
  have he : (m - v + (m - w)) % m = m - (v + w) % m := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [Nat.mod_eq_of_lt h,
        Nat.mod_eq_sub_mod (show m - v + (m - w) ≥ m by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod h.le,
        Nat.mod_eq_of_lt (show v + w - m < m by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
  simp only [reflectPair, Prod.mk.injEq]
  refine ⟨mem_testedPairs.mpr ⟨⟨hv', hw'⟩, ?_, coprime_reflect hd hvm hwm hc⟩,
    by omega, by omega⟩
  rw [he]
  exact (hY _ hr).2.2

/-- Reflection identifies wrapping and nonwrapping pairs, also for empty links. -/
theorem testedPairs_card (hY : Symmetric m Y) (hd : d ∣ m) :
    #(testedPairs m d Y) =
      2 * #((testedPairs m d Y).filter fun p => p.1 + p.2 < m) := by
  let P (p : ℕ × ℕ) := p.1 + p.2 < m
  let T := testedPairs m d Y
  have he : #(T.filter P) = #(T.filter fun p => ¬ P p) := by
    apply card_bij' (fun p _ => reflectPair m p) (fun p _ => reflectPair m p)
    · intro p hp
      obtain ⟨h, hlt⟩ := mem_filter.mp hp
      obtain ⟨h₁, h₂, _⟩ := reflectPair_spec hY hd h
      exact mem_filter.mpr ⟨h₁, fun h' => h₂.mp h' hlt⟩
    · intro p hp
      obtain ⟨h, hlt⟩ := mem_filter.mp hp
      obtain ⟨h₁, h₂, _⟩ := reflectPair_spec hY hd h
      exact mem_filter.mpr ⟨h₁, h₂.mpr hlt⟩
    · exact fun _ h => (reflectPair_spec hY hd (mem_filter.mp h).1).2.2
    · exact fun _ h => (reflectPair_spec hY hd (mem_filter.mp h).1).2.2
  change #T = 2 * #(T.filter P)
  rw [two_mul]
  exact (card_filter_add_card_filter_not (s := T) P).symm.trans (by rw [he])

private theorem link_coprime :
    Nat.Coprime (Nat.gcd v w) (Nat.gcd x n) ↔
      Nat.Coprime (Nat.gcd (Nat.gcd x v) w) n := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
    Nat.gcd_assoc x v w, ← Nat.gcd_assoc, Nat.gcd_comm (Nat.gcd v w) x]

/-- A nonwrapping tested pair is exactly a primitive cube with fixed first entry. -/
theorem mem_link_pair_iff_cube (hA : Symmetric n A) (hx : x ∈ A) :
    ((v, w) ∈ testedPairs (n - x) (Nat.gcd x n) (link (n - x) A) ∧ v + w < n - x) ↔
      (x, v, w) ∈ cubes n A := by
  simp only [mem_testedPairs, cubes, mem_filter, mem_product, link_coprime]
  constructor
  · rintro ⟨⟨⟨hv, hw⟩, hr, hc⟩, hlt⟩
    rw [Nat.mod_eq_of_lt hlt] at hr
    obtain ⟨hv, hvx⟩ := (mem_link_iff_add hA).mp hv
    obtain ⟨hw, hwx⟩ := (mem_link_iff_add hA).mp hw
    obtain ⟨hvw, hvwx⟩ := (mem_link_iff_add hA).mp hr
    exact ⟨⟨hx, hv, hw⟩, by rwa [add_comm], by rwa [add_comm], hvw,
      by rwa [add_assoc, add_comm x], hc⟩
  · rintro ⟨⟨_, hv, hw⟩, hxv, hxw, hvw, hxvw, hc⟩
    have hlt : v + w < n - x := by have := (hA _ hxvw).2.1; omega
    rw [Nat.mod_eq_of_lt hlt]
    refine ⟨⟨⟨(mem_link_iff_add hA).mpr ⟨hv, by rwa [add_comm]⟩,
      (mem_link_iff_add hA).mpr ⟨hw, by rwa [add_comm]⟩⟩,
      (mem_link_iff_add hA).mpr ⟨hvw, ?_⟩, hc⟩, hlt⟩
    rwa [add_comm _ x, ← add_assoc]

/-- Section 1. The factor of two counts the two choices of orientation. -/
theorem link_count (hA : Symmetric n A) (hx : x ∈ A) :
    #(testedPairs (n - x) (Nat.gcd x n) (link (n - x) A)) =
      2 * #((cubes n A).filter fun p => p.1 = x) := by
  have hd : Nat.gcd x n ∣ n - x :=
    Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  rw [testedPairs_card (link_symmetric _ _) hd]
  congr 1
  apply card_bij' (fun p _ => (x, p)) (fun p _ => p.2)
  · rintro ⟨v, w⟩ hp
    exact mem_filter.mpr ⟨(mem_link_pair_iff_cube hA hx).mp (mem_filter.mp hp), rfl⟩
  · rintro ⟨u, v, w⟩ hp
    obtain ⟨hu, he⟩ := mem_filter.mp hp
    change u = x at he
    subst u
    exact mem_filter.mpr ((mem_link_pair_iff_cube hA hx).mpr hu)
  · exact fun _ _ => rfl
  · rintro ⟨u, v, w⟩ hp
    exact Prod.ext (mem_filter.mp hp).2.symm rfl

/-- Summing over all first entries retains the ordered cube count. -/
theorem sum_link_count (hA : Symmetric n A) :
    ∑ x ∈ A, #(testedPairs (n - x) (Nat.gcd x n) (link (n - x) A)) = 2 * #(cubes n A) := by
  have hf : Set.MapsTo Prod.fst (cubes n A : Set (ℕ × ℕ × ℕ)) (A : Set ℕ) := by
    intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hf, mul_sum]
  exact sum_congr rfl fun _ hx => link_count hA hx

/-- The exceptional-link estimate in Section 1 with denominators cleared. -/
theorem bad_links_bound (hA : Symmetric n A) {B : Finset ℕ} (hB : B ⊆ A)
    {η : ℝ} (hη : 0 ≤ η) (hhalf : ∀ x ∈ B, 2 * x ≤ n)
    (hbad : ∀ x ∈ B, η * ((n - x : ℕ) : ℝ)^2 ≤
      #(testedPairs (n - x) (Nat.gcd x n) (link (n - x) A))) :
    (#B : ℝ) * (η * (n : ℝ)^2) ≤ 8 * #(cubes n A) := by
  let c (x : ℕ) := #(testedPairs (n - x) (Nat.gcd x n) (link (n - x) A))
  have hs : ∑ x ∈ B, c x ≤ 2 * #(cubes n A) := by
    rw [← sum_link_count hA]
    exact sum_le_sum_of_subset hB
  have hs' : ∑ x ∈ B, (c x : ℝ) ≤ 2 * #(cubes n A) := by exact_mod_cast hs
  have hp (x : ℕ) (hx : x ∈ B) : η * (n : ℝ)^2 ≤ 4 * c x := by
    have hm : (n : ℝ) ≤ 2 * ((n - x : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * (n - x) by have := hhalf x hx; omega)
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hm 2) hη
    have hcx : η * ((n - x : ℕ) : ℝ)^2 ≤ c x := hbad x hx
    linarith
  have ht := sum_le_sum hp
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at ht
  linarith

end EvenCubes
