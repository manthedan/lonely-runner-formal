module

public import EvenCubes.WeightDefs

/-! # Uniform finite error terms and refined row estimates

The constant κ added to each normalized hole weight absorbs the boundary
and bad-link errors, simultaneously for all resolutions used in the proof.
-/

@[expose] public section
namespace EvenCubes.Counts
open Finset

variable {M k g n x y : ℕ} [NeZero M] [NeZero k] [NeZero g]
  {A Z : Finset ℕ} {E : Finset (ZMod M)} {κ η : ℝ}

structure Stage (n x : ℕ) (A : Finset ℕ) (κ η : ℝ) (E : Finset (ZMod M)) : Prop where
  sym : Symmetric n A
  half : 2*x ≤ n
  lt : x < n
  pos : 0 < κ
  dvd : M ∣ n
  neg : ∀ u ∈ E, -u ∈ E
  dense : M < 3 * #E
  early : ∀ v < x, v ∈ A → (v : ZMod M) ∈ E → v ∈ bad n A η

def Budget (k M n x : ℕ) (A : Finset ℕ) (η κ : ℝ) : Prop :=
  (k : ℝ) * ((#(bad n A η) : ℝ) + 2 + M) * 2 ≤ κ * ((n : ℝ) - x)

omit [NeZero M] [NeZero g] in
theorem base_neg (hd : g ∣ M) (he : ∀ u ∈ E, -u ∈ E) (i : ZMod g) :
    base E (-i) = base E i := by
  unfold base
  suffices #(E.filter fun v => (v.cast : ZMod g) = -i) =
      #(E.filter fun v => (v.cast : ZMod g) = i) by rw [this]
  refine card_bij' (fun v _ => -v) (fun v _ => -v) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv,h⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨he v hv,by rw [ZMod.cast_neg hd,h,neg_neg]⟩
  · intro v hv
    obtain ⟨hv,h⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨he v hv,by rw [ZMod.cast_neg hd,h]⟩
  · exact fun _ _ => neg_neg _
  · exact fun _ _ => neg_neg _

variable (s : Stage n x A κ η E)
include s

omit [NeZero g] in
theorem Stage.prefix_bound (hg : Nat.gcd M k = g) (r : ZMod k) {t : ℕ} (ht : t ≤ x) :
    (t : ℝ) * base E (r.cast : ZMod g) ≤
      k * (count (holes t A) r + #(bad n A η) + 1 + M) := by
  have hs : refinedPrefix E r t ⊆ (row (holes t A) r ∪ bad n A η) ∪ {0} := by
    intro v hv
    obtain ⟨hv,he,hr⟩ := mem_filter.mp hv
    have hvt := mem_range.mp hv
    by_cases hz : v = 0
    · simp [hz]
    apply mem_union_left
    by_cases ha : v ∈ A
    · exact mem_union_right _ (s.early _ (by omega) ha he)
    exact mem_union_left _ (mem_row.mpr ⟨mem_holes.mpr ⟨by omega,ha⟩,hr⟩)
  have hcard := (card_le_card hs).trans (card_union_le ..)
  rw [card_singleton] at hcard
  have h := (crt_prefix_bound hg E r t).1.trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (hcard.trans (Nat.add_le_add_right (card_union_le ..) _)) M))
  have h' := Nat.mul_le_mul_left g h
  rw [← mul_assoc g (M.lcm k),show g * M.lcm k = M*k by rw [← hg,Nat.gcd_mul_lcm]] at h'
  rw [base,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos M))]
  unfold count
  rw [show (E.filter fun v => (v.cast : ZMod g) = r.cast) = compatibleRows E g r by rfl]
  rw [mul_left_comm, mul_comm _ (M : ℝ), ← mul_assoc (M : ℝ)]
  exact_mod_cast h'

omit [NeZero g] in
theorem Stage.nonneg (hb : Budget k M n x A η κ) (hg : Nat.gcd M k = g)
    (a : ZMod k → ℝ) (ha : ∀ r, a r = base E (r.cast : ZMod g)) (r : ZMod k) :
    0 ≤ H n x A κ a r := by
  have hm : (x : ℝ) < n := Nat.cast_lt.mpr s.lt
  have hc : count (holes x A) r ≤ count (holes n A) r := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro v hv
    have := s.lt
    simp at hv ⊢
    grind
  unfold H
  rw [ha, ← neg_le_iff_add_nonneg, le_div_iff₀ (sub_pos.mpr hm)]
  unfold Budget at hb
  linarith only [s.prefix_bound hg r le_rfl,hb,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg k),
    mul_nonneg s.pos.le (sub_nonneg.mpr hm.le),Nat.cast_nonneg (α := ℝ) k]

omit [NeZero g] in
theorem Stage.pairs (hb : Budget k M n x A η κ) (hg : Nat.gcd M k = g)
    (a : ZMod k → ℝ) (ha : ∀ r, a r = base E (r.cast : ZMod g))
    (hy : y ≤ x) (r : ZMod k) :
    1 ≤ H n x A κ a r + H n x A κ a (r+(y : ZMod k)) +
      C n x (link (n-y) A) r := by
  have hm : (x : ℝ) < n := Nat.cast_lt.mpr s.lt
  have hd : g ∣ M := hg ▸ Nat.gcd_dvd_left M k
  have hdk : g ∣ k := hg ▸ Nat.gcd_dvd_right M k
  have hp := s.prefix_bound hg r (Nat.sub_le x y)
  rw [Nat.cast_sub hy] at hp
  have hq := s.prefix_bound hg ((n : ZMod k)-r) hy
  rw [ZMod.cast_sub hdk,ZMod.cast_natCast hdk,
    (ZMod.natCast_eq_zero_iff n g).mpr (hd.trans s.dvd),zero_sub,base_neg hd s.neg] at hq
  have hu := s.prefix_bound hg (r+(y : ZMod k)) le_rfl
  have hc := Nat.cast_le (α := ℝ) |>.mpr (pair_count s.sym hy s.lt r)
  have ht := Nat.cast_le (α := ℝ) |>.mpr (row_interval (r+(y : ZMod k)) x n)
  push_cast at hc ht
  unfold H C
  rw [ha, ha]
  simp only [count] at hp hq hu ⊢
  unfold Budget at hb
  have hr : (1 - 2 * κ) * ((n : ℝ)-x) ≤
      (k * (#(row (holes n A) r) : ℝ) - x * base E (r.cast : ZMod g)) +
      (k * (#(row (holes n A) (r+(y : ZMod k))) : ℝ) -
        x * base E ((r+(y : ZMod k)).cast : ZMod g)) +
      k * (#(row (link (n-y) A) r) : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg k),ht,hp,hq,hu,hb,
      mul_nonneg s.pos.le (sub_nonneg.mpr hm.le)]
  have := (le_div_iff₀ (sub_pos.mpr hm)).mpr hr
  rw [add_div,add_div] at this
  linarith only [this]

end EvenCubes.Counts
