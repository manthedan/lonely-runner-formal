module

public import IntervalCubes.Definitions

/-! Counting residues in complete and partial periods. -/

@[expose] public section

namespace IntervalCubes
open Finset

/-- Apply a unit to consecutive blocks of representatives. -/
theorem residue_count {d u : ℕ} (hd : 0 < d) (hu : Nat.Coprime u d)
    (a q : ℕ) (R : Finset ℕ) (hR : R ⊆ range d) :
    #((Ico a (a + q * d)).filter fun x => u * x % d ∈ R) = q * #R := by
  let F : ℕ → ℕ × ℕ := fun x => ((x - a) / d, u * x % d)
  let X := Ico a (a + q * d)
  have inj : Set.InjOn F X := by
    intro x hx y hy he
    have hxa := (mem_Ico.mp hx).1
    have hya := (mem_Ico.mp hy).1
    have e : u * x ≡ u * y [MOD d] := congrArg Prod.snd he
    have f : (x - a) / d = (y - a) / d := congrArg Prod.fst he
    have g := Nat.ModEq.cancel_left_of_coprime hu.symm e
    have k : (x - a) % d = (y - a) % d :=
      Nat.ModEq.add_left_cancel (Nat.ModEq.refl a)
        (by rwa [Nat.add_sub_of_le hxa, Nat.add_sub_of_le hya])
    have h := Nat.mod_add_div (x - a) d
    rw [f, k, Nat.mod_add_div] at h
    omega
  have e : X.image F = range q ×ˢ range d := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨h1,h2⟩ := mem_Ico.mp hx
      exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr
        (show x - a < q * d by omega)), mem_range.mpr (Nat.mod_lt _ hd)⟩
    · rw [card_image_of_injOn inj]
      simp [X]
  have img : image F (X.filter fun x => u * x % d ∈ R) = range q ×ˢ R := by
    ext ⟨i,j⟩
    constructor
    · intro hp
      obtain ⟨x,hx,hf⟩ := mem_image.mp hp
      obtain ⟨hx,hr⟩ := mem_filter.mp hx
      have h : (i,j) ∈ range q ×ˢ range d := e ▸ mem_image.mpr ⟨x,hx,hf⟩
      exact mem_product.mpr ⟨(mem_product.mp h).1, (congrArg Prod.snd hf : u * x % d = j) ▸ hr⟩
    · intro hp
      obtain ⟨hi,hj⟩ := mem_product.mp hp
      have h : (i,j) ∈ X.image F := by rw [e]; exact mem_product.mpr ⟨hi,hR hj⟩
      obtain ⟨x,hx,hf⟩ := mem_image.mp h
      have h' : u * x % d = j := congrArg Prod.snd hf
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, by rwa [h']⟩, hf⟩
  have hc := congrArg Finset.card img
  rw [card_image_of_injOn (inj.mono (by exact filter_subset _ _)), card_product, card_range] at hc
  exact hc

/-- Partial periods are bounded by including one extra block. -/
theorem residue_upper {d u a n : ℕ} {X R : Finset ℕ}
    (hd : 0 < d) (hu : Nat.Coprime u d) (hR : R ⊆ range d)
    (hX : ∀ x ∈ X, a ≤ x ∧ x < a + n ∧ u * x % d ∈ R) :
    #X * d ≤ (n + d) * #R := by
  have hl := Nat.lt_mul_div_succ n hd
  rw [Nat.mul_comm] at hl
  have hs : X ⊆ (Ico a (a + (n / d + 1) * d)).filter fun x => u * x % d ∈ R := by
    intro x hx
    obtain ⟨ha,hb,hr⟩ := hX x hx
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨ha, by omega⟩,hr⟩
  have h := card_le_card hs
  rw [residue_count hd hu _ _ R hR] at h
  calc
    _ ≤ ((n / d + 1) * #R) * d := Nat.mul_le_mul_right d h
    _ = (n / d * d + d) * #R := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_mul_le_self n d) d)

namespace Orders

def middle (d : ℕ) := Icc (d / 3 + 1) (2 * (d / 3) + 1)

lemma middle_sub {d : ℕ} (hd : d % 3 = 2) : middle d ⊆ range d := by
  intro x hx
  have := mem_Icc.mp hx
  exact mem_range.mpr (by omega)

lemma middle_card {d : ℕ} (hd : d % 3 = 2) : 3 * #(middle d) = d + 1 := by
  rw [middle,Nat.card_Icc]
  omega

lemma mem_middle {d u v : ℕ} (hd : d % 3 = 2) :
    u * v % d ∈ middle d ↔ arc d u v := by
  rw [middle, mem_Icc, arc]
  omega

end Orders

open Orders in
theorem band_card {m d u : ℕ} (hd : d % 3 = 2) (hdm : d ∣ m) (hu : Nat.Coprime u d) :
    3 * (band m d u).card = m + m / d := by
  have h := residue_count (show 0 < d by omega) hu 0 (m / d) (middle d) (middle_sub hd)
  rw [Nat.div_mul_cancel hdm, zero_add] at h
  have e : band m d u = (Ico 0 m).filter fun x => u * x % d ∈ middle d := by
    ext x
    rw [band,mem_filter,mem_filter,mem_middle hd,mem_Ico,mem_Ico]
    by_cases hx : x = 0
    · simp [hx,arc]
    · simp [show 1 ≤ x by omega]
  rw [e,h,← mul_assoc,mul_comm 3, mul_assoc,middle_card hd, mul_add,Nat.div_mul_cancel hdm,mul_one]

end IntervalCubes
