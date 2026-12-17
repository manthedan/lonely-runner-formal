module

public import DoubleGap.Grid

@[expose] public section

/-!
Counting a translated grid and integrating the floor functions.
The lattice count and the floor integrals adapt Ali Uyar's Overlap.lean
(MIT), with arbitrary real offsets and both orderings of the speeds.
-/
open MeasureTheory Set
noncomputable section
namespace LonelyRunner.DoubleGap

def stripe (d : ℝ) (x : UnitAddCircle) : ℝ :=
  (badArc 1 d).indicator (fun _ => (1:ℝ)) x

private theorem grid_iff {b : ℕ} (hb : 0 < b) (j : ℕ) (t d : ℝ) :
    ((((j:ℝ)+t)/b : ℝ) : UnitAddCircle) ∈ badArc 1 d ↔
      ∃ k : ℤ, |(k:ℝ)+t| ≤ b*d ∧ (k : ZMod b) = (j : ZMod b) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  let z := ((j:ℝ)+t)/b
  change ‖(1:ℕ) • _‖ ≤ d ↔ _
  rw [one_smul, ← distZ_eq_norm]
  change distZ z ≤ d ↔ _
  have he (m : ℤ) : (b:ℝ)*(z-m) = (j-(b:ℝ)*m)+t := by dsimp [z]; field_simp; ring
  constructor
  · intro h
    refine ⟨(j:ℤ)-(b:ℤ)*round z, ?_, ?_⟩
    · push_cast; rw [← he, abs_mul, abs_of_pos hb']; exact mul_le_mul_of_nonneg_left h hb'.le
    · simp
  · rintro ⟨k,hk,hcon⟩
    have hc : (k : ZMod b) = ((j : ℤ) : ZMod b) := by simpa using hcon
    obtain ⟨m,hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ b).mp hc
    have he' : (j:ℝ)-(k:ℝ) = b*m := by exact_mod_cast hm
    apply le_trans (round_le z m)
    apply (mul_le_mul_iff_right₀ hb').mp
    rwa [← abs_of_pos hb', ← abs_mul, he, show (j:ℝ)-b*m=k by linarith, abs_of_pos hb']

theorem grid_count {b : ℕ} (hb : 0 < b) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2) (t : ℝ) :
    ∑ j ∈ Finset.range b, stripe d (((j:ℝ)+t)/b : ℝ) =
       (⌊(b:ℝ)*d-t⌋ : ℝ) + (⌊(b:ℝ)*d+t⌋ : ℝ) + 1 := by
  classical
  have : NeZero b := ⟨hb.ne'⟩
  let H := Finset.Icc (-⌊(b:ℝ)*d+t⌋) ⌊(b:ℝ)*d-t⌋
  let K := (Finset.range b).filter fun (j : ℕ) => ((((j:ℝ)+t)/b : ℝ) : UnitAddCircle) ∈ badArc 1 d
  have hH (k : ℤ) : k ∈ H ↔ |(k:ℝ)+t| ≤ b*d := by
    change k ∈ Finset.Icc _ _ ↔ _
    rw [Finset.mem_Icc, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  let index (k : ℤ) := (k : ZMod b).val
  have hindex (k : ℤ) : (index k : ZMod b) = k := ZMod.natCast_zmod_val _
  have hcard : H.card = K.card := by
    apply Finset.card_bij (fun k _ => index k)
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
        (grid_iff hb _ _ _).mpr ⟨k,(hH k).mp hk,(hindex k).symm⟩⟩
    · intro k hk l hl h
      have he : (k : ZMod b) = (l : ZMod b) := by rw [← hindex k, ← hindex l, h]
      have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ b).mp he
      have hkn := abs_le.mp ((hH k).mp hk)
      have hln := abs_le.mp ((hH l).mp hl)
      have hb' : (0:ℝ) < b := by exact_mod_cast hb
      have hw : 2*((b:ℝ)*d) < b := by nlinarith [mul_pos hb' (sub_pos.mpr hd')]
      have H1 : l-k < (b:ℤ) := by exact_mod_cast (show (l:ℝ)-k < b by linarith [hln.2,hkn.1])
      have H2 : k-l < (b:ℤ) := by exact_mod_cast (show (k:ℝ)-l < b by linarith [hkn.2,hln.1])
      by_cases hkl : k ≤ l
      · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ l-k) H1 hdiv; omega
      · have hdiv' : (b:ℤ) ∣ k-l := by simpa only [neg_sub] using dvd_neg.mpr hdiv
        have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ k-l) H2 hdiv'; omega
    · intro j hj
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      obtain ⟨k,hk,he⟩ := (grid_iff hb _ _ _).mp hj'
      exact ⟨k,(hH k).mpr hk,by dsimp [index]; rw [he, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]⟩
  have hk : (∑ j ∈ Finset.range b, stripe d (((j:ℝ)+t)/b : ℝ)) = K.card := by
    simp only [stripe,K, Finset.card_filter, Set.indicator, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hk, ← hcard]
  have hbd : (0:ℝ) ≤ b*d := by positivity
  have hh : -⌊(b:ℝ)*d+t⌋ ≤ ⌊(b:ℝ)*d-t⌋+1 := by
    have hw : (-⌊(b:ℝ)*d+t⌋:ℤ) < ⌊(b:ℝ)*d-t⌋+2 := by
      exact_mod_cast (show -(⌊(b:ℝ)*d+t⌋:ℝ) < (⌊(b:ℝ)*d-t⌋:ℝ)+2 by
        linarith [Int.lt_floor_add_one ((b:ℝ)*d+t),Int.lt_floor_add_one ((b:ℝ)*d-t)])
    omega
  have he := Int.card_Icc_of_le _ _ hh
  exact_mod_cast (by dsimp [H]; omega : (H.card : ℤ) = ⌊(b:ℝ)*d-t⌋+⌊(b:ℝ)*d+t⌋+1)

def floorFn (t : ℝ) : ℝ := (⌊t⌋ : ℝ)

theorem floorMono : Monotone floorFn := fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)
local notation "φ" => sawtoothVariance

private theorem area_pos {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (∫ t in A..B, floorFn t) = (B^2-B+φ B-(A^2-A+φ A))/2 := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    (floorMono.intervalIntegrable (μ := volume) (a := 0) (b := A)) (floorMono.intervalIntegrable (b := B))
  unfold floorFn at *
  rw [integral_floor_zero ha, integral_floor_zero hb] at he
  linarith

theorem area_all (A B : ℝ) :
    (∫ t in A..B, floorFn t) = (B^2-B+φ B-(A^2-A+φ A))/2 := by
  obtain ⟨n,hn⟩ := exists_int_gt (max (-A) (-B))
  have hn' := max_lt_iff.mp hn
  have h := area_pos (show 0 ≤ A+n by linarith [hn'.1]) (show 0 ≤ B+n by linarith [hn'.2])
  have hf : (fun z : ℝ => floorFn (z+n)) = fun z => floorFn z + n := by
    ext z
    simp [floorFn,Int.floor_add_intCast]
  have hp (x : ℝ) : φ (x+n) = φ x := by simp [sawtoothVariance]
  rw [← intervalIntegral.integral_comp_add_right, hf, intervalIntegral.integral_add
    floorMono.intervalIntegrable intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
    hp, hp] at h
  linarith

theorem area_pair {a : ℝ} (ha : 0 < a) (b d : ℝ) :
    (∫ z in -d..d, floorFn (b*d-a*z) + floorFn (b*d+a*z) + 1) =
      4*b*d^2 + (φ ((b+a)*d)-φ ((b-a)*d))/a := by
  let A := (b-a)*d
  let B := (b+a)*d
  have hi : IntervalIntegrable (fun z => floorFn (b*d+a*z)) volume (-d) d :=
    (floorMono.comp (show Monotone (fun z : ℝ => b*d+a*z) by intro x y h; dsimp; gcongr)).intervalIntegrable
  have hj : IntervalIntegrable (fun z => floorFn (b*d-a*z)) volume (-d) d :=
    (floorMono.comp_antitone (show Antitone (fun z : ℝ => b*d-a*z) by intro x y h; dsimp; gcongr)).intervalIntegrable
  have hplus := intervalIntegral.integral_comp_add_mul (a := -d) (b := d) floorFn ha.ne' (b*d)
  have hneg := intervalIntegral.integral_comp_add_mul (a := -d) (b := d) floorFn (neg_ne_zero.mpr ha.ne') (b*d)
  simp only [neg_mul, ← sub_eq_add_neg, smul_eq_mul] at hneg
  rw [show b*d+a*(-d) = A by dsimp [A]; ring, show b*d+a*d = B by dsimp [B]; ring, area_all, smul_eq_mul] at hplus
  rw [show b*d-a*(-d) = B by dsimp [B]; ring, show b*d-a*d = A by dsimp [A]; ring, area_all] at hneg
  have hij : IntervalIntegrable (fun z => floorFn (b*d-a*z) + floorFn (b*d+a*z)) volume (-d) d := hj.add hi
  rw [intervalIntegral.integral_add hij intervalIntegrable_const, intervalIntegral.integral_add hj hi,
    hplus, hneg, intervalIntegral.integral_const, smul_eq_mul]
  dsimp [A,B]; field_simp; ring

end LonelyRunner.DoubleGap
