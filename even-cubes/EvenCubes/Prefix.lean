module

public import EvenCubes.Sieve
public import EvenCubes.Stopping

/-! # Counts on refined residue classes in a prefix

For noncoprime moduli the compatible residues are exactly the ones agreeing
modulo their gcd. Each occurs once in a full period. Truncation costs at most
one full period of compatible residues, even for an empty prefix.
-/

@[expose] public section

namespace EvenCubes

open Finset

/-- Bracket a prefix by two complete periods, with denominators cleared. -/
theorem periodic_prefix (P : ℕ → Prop) [DecidablePred P] {L : ℕ} (hL : 0 < L)
    (hp : Function.Periodic P L) (t : ℕ) :
    let c := ((range L).filter P).card
    let a := ((range t).filter P).card
    t * c ≤ L * (a + c) ∧ L * a ≤ (t + L) * c := by
  let c := ((range L).filter P).card
  let a := ((range t).filter P).card
  let q := t / L
  have hl : L * q ≤ t := Nat.mul_div_le t L
  have hu : t ≤ L * (q + 1) := (Nat.lt_mul_div_succ t hL).le
  have hlo := card_le_card (filter_subset_filter P (range_mono hl))
  have hhi := card_le_card (filter_subset_filter P (range_mono hu))
  rw [count_periods P L q hp] at hlo
  rw [count_periods P L (q + 1) hp] at hhi
  change c * q ≤ a at hlo
  change a ≤ c * (q + 1) at hhi
  constructor
  · calc
      t * c ≤ L * (q + 1) * c := Nat.mul_le_mul_right _ hu
      _ = L * (c * q + c) := by ring
      _ ≤ L * (a + c) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hlo _)
  · calc
      L * a ≤ L * (c * (q + 1)) := Nat.mul_le_mul_left _ hhi
      _ = (L * q + L) * c := by ring
      _ ≤ (t + L) * c := Nat.mul_le_mul_right _ (Nat.add_le_add_right hl _)

variable {M k g : ℕ} [NeZero M] [NeZero k]

/-- The integers in [0,t) in E modulo M and in one prescribed class modulo k. -/
def refinedPrefix (E : Finset (ZMod M)) (r : ZMod k) (t : ℕ) : Finset ℕ :=
  (range t).filter fun x => (x : ZMod M) ∈ E ∧ (x : ZMod k) = r

/-- Rows in E above the same class modulo g as r. -/
def compatibleRows (E : Finset (ZMod M)) (g : ℕ) (r : ZMod k) : Finset (ZMod M) :=
  E.filter fun e => (e.cast : ZMod g) = r.cast

/-- Generalized CRT with the overlap condition built into the target. -/
theorem refinedPrefix_period (hg : Nat.gcd M k = g) (E : Finset (ZMod M)) (r : ZMod k) :
    #(refinedPrefix E r (Nat.lcm M k)) = #(compatibleRows E g r) := by
  subst g
  apply card_bij (fun (x : ℕ) _ => (x : ZMod M))
  · intro x hx
    obtain ⟨_, he, hxr⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨he, ?_⟩
    rw [← hxr, ZMod.cast_natCast (Nat.gcd_dvd_left M k),
      ZMod.cast_natCast (Nat.gcd_dvd_right M k)]
  · intro x hx y hy hxy
    obtain ⟨hx, _, hxr⟩ := mem_filter.mp hx
    obtain ⟨hy, _, hyr⟩ := mem_filter.mp hy
    have hm := (ZMod.natCast_eq_natCast_iff x y M).mp hxy
    have hk := (ZMod.natCast_eq_natCast_iff x y k).mp (hxr.trans hyr.symm)
    exact (Nat.mod_lcm hm hk).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  · intro e he
    obtain ⟨he, her⟩ := mem_filter.mp he
    have hc : e.val ≡ r.val [MOD Nat.gcd M k] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, ZMod.natCast_val]
      exact her
    let x := Nat.chineseRemainder' hc
    have hxM : (x.val : ZMod M) = e :=
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr x.property.1).trans (ZMod.natCast_zmod_val _)
    have hxk : (x.val : ZMod k) = r :=
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr x.property.2).trans (ZMod.natCast_zmod_val _)
    have hlt : x.val < Nat.lcm M k :=
      Nat.chineseRemainder'_lt_lcm hc (NeZero.ne M) (NeZero.ne k)
    exact ⟨x.val, mem_filter.mpr ⟨mem_range.mpr hlt, hxM.symm ▸ he, hxk⟩, hxM⟩

/-- Two-sided CRT prefix estimate. The error before clearing denominators
is at most the number of compatible rows. -/
theorem refinedPrefix_bounds (hg : Nat.gcd M k = g) (E : Finset (ZMod M)) (r : ZMod k)
    (t : ℕ) :
    t * #(compatibleRows E g r) ≤ Nat.lcm M k * (#(refinedPrefix E r t) + #(compatibleRows E g r)) ∧
    Nat.lcm M k * #(refinedPrefix E r t) ≤ (t + Nat.lcm M k) * #(compatibleRows E g r) := by
  let P (x : ℕ) := (x : ZMod M) ∈ E ∧ (x : ZMod k) = r
  have hp : Function.Periodic P (Nat.lcm M k) := by
    intro x
    have hm := (ZMod.natCast_eq_zero_iff (Nat.lcm M k) M).mpr (Nat.dvd_lcm_left M k)
    have hk := (ZMod.natCast_eq_zero_iff (Nat.lcm M k) k).mpr (Nat.dvd_lcm_right M k)
    simp only [P, Nat.cast_add, hm, hk, add_zero]
  rw [← refinedPrefix_period hg E r]
  exact periodic_prefix P (Nat.lcm_pos (NeZero.pos M) (NeZero.pos k)) hp t

/-- Refined prefix estimate, with an error uniform in the residue class. -/
theorem crt_prefix_bound (hg : Nat.gcd M k = g) (E : Finset (ZMod M)) (r : ZMod k) (t : ℕ) :
    t * #(compatibleRows E g r) ≤ Nat.lcm M k * (#(refinedPrefix E r t) + M) ∧
    Nat.lcm M k * #(refinedPrefix E r t) ≤ t * #(compatibleRows E g r) + Nat.lcm M k * M := by
  have hc : #(compatibleRows E g r) ≤ M := by
    simpa [ZMod.card] using card_le_univ (compatibleRows E g r)
  obtain ⟨hl, hu⟩ := refinedPrefix_bounds hg E r t
  rw [add_mul] at hu
  exact ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hc _)),
    hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)⟩

end EvenCubes
