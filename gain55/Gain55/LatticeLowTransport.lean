module

public import Gain55.LatticeLowCells

@[expose] public section

/-!
The sizes N ≥ R₀ of (20a). As in Section 10 an integer u becomes the interval
[(u-3)/N, (u+3)/N] with density 1/6. In units of 1/R₀ its overlap with a cell is a difference of
two clamped linear functions, so no integrals are needed. Intervals of one residue class modulo
six are adjacent, which bounds the mass in a cell by a telescoping sum. The two row
optimizations over the copies of `cellRows` then give (20a).
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-! ### Overlaps with cells -/

/-- The length of (-∞, t] in the cell [i-3, i-2]. -/
def cellRamp (i : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (t+3-i))

theorem cellRamp_mono (i : ℕ) : Monotone (cellRamp i) := fun s t h =>
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

theorem cellRamp_mem (i : ℕ) (t : ℝ) : cellRamp i t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The cells 0 ≤ i < M tile [-3, M-3]. -/
theorem cellRamp_sum (M : ℕ) {t : ℝ} (h₀ : 0 ≤ t+3) (h₁ : t+3 ≤ M) :
    ∑ i ∈ range M, cellRamp i t = t+3 := by
  have key (m : ℕ) : ∑ i ∈ range m, cellRamp i t = min (m:ℝ) (t+3) := by
    induction m with
    | zero => simpa using h₀
    | succ m ih =>
      rw [sum_range_succ, ih, cellRamp]
      push_cast
      rcases le_total (t+3) m with h|h
      · rw [min_eq_right h, min_eq_right (by linarith : t+3 ≤ m+1),
          min_eq_right (by linarith : t+3-m ≤ 1), max_eq_left (by linarith), add_zero]
      rcases le_total (t+3) (m+1) with h'|h'
      · rw [min_eq_left h, min_eq_right h', min_eq_right (by linarith : t+3-m ≤ 1),
          max_eq_right (by linarith)]
        ring
      · rw [min_eq_left h, min_eq_left h', min_eq_left (by linarith : 1 ≤ t+3-m),
          max_eq_right zero_le_one]
  rw [key, min_eq_right h₁]

/-- The overlap of the interval of radius 3ρ about uρ with the cell i. -/
def cellOverlap (ρ : ℝ) (u i : ℕ) : ℝ := cellRamp i ((u+3)*ρ) - cellRamp i ((u-3)*ρ)

variable {ρ : ℝ}

theorem cellOverlap_nonneg (hρ : 0 ≤ ρ) (u i : ℕ) : 0 ≤ cellOverlap ρ u i :=
  sub_nonneg.mpr (cellRamp_mono i (mul_le_mul_of_nonneg_right (by linarith) hρ))

/-- The overlaps add up to the whole length. -/
theorem cellOverlap_sum (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) {u c : ℕ} (hu : u*ρ ≤ c) :
    ∑ i ∈ range (c+6), cellOverlap ρ u i = 6*ρ := by
  have hu' : 0 ≤ u*ρ := by positivity
  unfold cellOverlap
  rw [sum_sub_distrib, cellRamp_sum _ (by linarith) (by push_cast; linarith),
    cellRamp_sum _ (by linarith) (by push_cast; linarith)]
  ring

/-- An interval that meets the cell i has its center in the cell enlarged by 3. -/
theorem cellOverlap_support (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) {u i : ℕ} (h : cellOverlap ρ u i ≠ 0) :
    (i:ℝ) - 6 ≤ u*ρ ∧ u*ρ ≤ i+1 := by
  unfold cellOverlap cellRamp at h
  constructor <;> by_contra! h'
  · refine h ?_
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)),
      max_eq_left ((min_le_right _ _).trans (by linarith)), sub_self]
  · refine h ?_
    rw [min_eq_left (by linarith), min_eq_left (by linarith), sub_self]

/-- The intervals of one residue class modulo six do not overlap. -/
theorem cellOverlap_class (hρ : 0 ≤ ρ) (S : Finset ℕ) {s : ℕ} (hS : ∀ u ∈ S, u % 6 = s) (i : ℕ) :
    ∑ u ∈ S, cellOverlap ρ u i ≤ 1 := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ u ∈ S, u/6 < K := by
    refine ⟨S.sup (fun u => u/6) + 1, fun u hu => Nat.lt_succ_of_le ?_⟩
    exact le_sup (f := fun u => u/6) hu
  let f (k : ℕ) : ℝ := cellRamp i ((6*k+s-3)*ρ)
  have hf (k : ℕ) : cellOverlap ρ (6*k+s) i = f (k+1) - f k := by
    simp only [cellOverlap, f]
    push_cast
    congr 2
    ring
  have hi : Set.InjOn (fun u => u/6) (S : Set ℕ) := fun u hu v hv h => by
    have h₁ := hS u hu
    have h₂ := hS v hv
    simp only at h
    omega
  calc ∑ u ∈ S, cellOverlap ρ u i = ∑ u ∈ S, cellOverlap ρ (6*(u/6)+s) i :=
        sum_congr rfl fun u hu => by rw [← hS u hu, Nat.div_add_mod]
    _ = ∑ k ∈ S.image (fun u => u/6), cellOverlap ρ (6*k+s) i :=
        (sum_image (f := fun k => cellOverlap ρ (6*k+s) i) hi).symm
    _ ≤ ∑ k ∈ range K, cellOverlap ρ (6*k+s) i :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun u hu => mem_range.mpr (hK u hu))
          fun k _ _ => cellOverlap_nonneg hρ _ _
    _ = f K - f 0 := by simp_rw [hf]; exact sum_range_sub f K
    _ ≤ 1 := by
        linarith [(cellRamp_mem i ((6*(K:ℕ)+s-3)*ρ)).2, (cellRamp_mem i ((6*(0:ℕ)+s-3)*ρ)).1]

/-! ### The copies -/

/-- The bound for a primary cell i of residue s and a partner cell j of residue t. -/
def cellEntry (r s t i j : ℕ) : ℕ :=
  if s % 3 = 0 ∧ t % 3 = 0 then 0 else cellPair r (lowDivisor s t) i j

/-- The entry of `cellRows` that belongs to the residue s. -/
def cellClass (r s i : ℕ) : ℕ := (cellRows r i).getD (([5, 0, 2, 4, 3, 1] : List ℕ).getD s 0) 0

/-- The multiplicity table. Each entry of `cellRows` is the optimum over its copies. -/
theorem cellClass_dual (r i : ℕ) {s : ℕ} (hs : s < 6) : ∃ t, cellClass r s i = 18*r*6*t +
    25*∑ k ∈ range 6, ∑ j ∈ range (4*r/3+6), (cellEntry r s k i j - t) := by
  have e₁ (g t : ℕ) : ((cellRow r g i).map (· - t)).sum =
      ∑ j ∈ range (4*r/3+6), (cellPair r g i j - t) := by
    rw [cellRow, List.map_map, low_sum_range]; rfl
  have e₂ (t : ℕ) : ((cellRow r 1 i ++ cellRow r 2 i).map (· - t)).sum =
      ∑ j ∈ range (4*r/3+6), (cellPair r 1 i j - t) +
        ∑ j ∈ range (4*r/3+6), (cellPair r 2 i j - t) := by
    rw [List.map_append, List.sum_append, e₁, e₁]
  have h₁ (b : ℕ) := lowBest_dual (cellRow r 1 i) (18*r*6) b
  have h₂ (b : ℕ) := lowBest_dual (cellRow r 1 i ++ cellRow r 2 i) (18*r*6) b
  simp_rw [e₁] at h₁
  simp_rw [e₂] at h₂
  interval_cases s
  · obtain ⟨t, h⟩ := h₂ (25*2)
    refine ⟨t, h.trans ?_⟩
    simp [sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2,
      sum_range_succ _ 1, cellEntry, lowDivisor]
    ring
  · obtain ⟨t, h⟩ := h₁ (25*6)
    refine ⟨t, h.trans ?_⟩
    simp [sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2,
      sum_range_succ _ 1, cellEntry, lowDivisor]
    ring
  · obtain ⟨t, h⟩ := h₂ (25*3)
    refine ⟨t, h.trans ?_⟩
    simp [sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2,
      sum_range_succ _ 1, cellEntry, lowDivisor]
    ring
  · obtain ⟨t, h⟩ := h₁ (25*4)
    refine ⟨t, h.trans ?_⟩
    simp [sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2,
      sum_range_succ _ 1, cellEntry, lowDivisor]
    ring
  · obtain ⟨t, h⟩ := h₂ (25*3)
    refine ⟨t, h.trans ?_⟩
    simp [sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2,
      sum_range_succ _ 1, cellEntry, lowDivisor]
    ring
  · obtain ⟨t, h⟩ := h₁ (25*6)
    refine ⟨t, h.trans ?_⟩
    simp [sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2,
      sum_range_succ _ 1, cellEntry, lowDivisor]
    ring

/-- The outer optimization runs over the six copies of the primary cells. -/
theorem lowCellValue_dual (r : ℕ) : ∃ t, lowCellValue r = 18*r*6*t +
    25*∑ s ∈ range 6, ∑ i ∈ range (4*r/3+6), (cellClass r s i - t) := by
  obtain ⟨t, h⟩ := lowBest_dual ((List.range (4*r/3+6)).flatMap (cellRows r)) (18*r*6) 25
  refine ⟨t, h.trans ?_⟩
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, low_sum_range, sum_comm]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_range_succ, range_zero, sum_empty, cellClass, cellRows,
    Function.comp_apply, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.getD_cons_zero, List.getD_cons_succ]
  ring

/-! ### Sums over copies -/

/-- The mass of the copy p = (s,i) after the transport, in units of the full cell. -/
def cellMass (ρ : ℝ) (L : Finset ℕ) (a : ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  ∑ u ∈ L with u % 6 = p.1, a u * cellOverlap ρ u p.2

/-- Summing over copies and then over integers is the same as summing over integers. -/
theorem cellMass_sum (L : Finset ℕ) (a : ℕ → ℝ) (M : ℕ) (g : ℕ × ℕ → ℝ) :
    ∑ p ∈ range 6 ×ˢ range M, cellMass ρ L a p * g p =
      ∑ u ∈ L, a u * ∑ i ∈ range M, cellOverlap ρ u i * g (u % 6, i) := by
  unfold cellMass
  simp_rw [sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_product, mul_sum,
    sum_eq_single_of_mem (u % 6) (mem_range.mpr (Nat.mod_lt _ (by norm_num)))]
  · exact sum_congr rfl fun i _ => by rw [ite_eq_left rfl, mul_assoc]
  · exact fun s _ hs => sum_eq_zero fun i _ => ite_eq_right (Ne.symm hs)

theorem cellMass_mem (hρ : 0 ≤ ρ) {L : Finset ℕ} {a : ℕ → ℝ}
    (ha : ∀ u ∈ L, a u ∈ Set.Icc (0:ℝ) 1) (p : ℕ × ℕ) : cellMass ρ L a p ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun u hu =>
      mul_nonneg (ha u (mem_filter.mp hu).1).1 (cellOverlap_nonneg hρ _ _)
  · refine le_trans (sum_le_sum fun u hu => ?_)
      (cellOverlap_class hρ (L.filter (· % 6 = p.1)) (fun u hu => (mem_filter.mp hu).2) p.2)
    exact mul_le_of_le_one_left (cellOverlap_nonneg hρ _ _) (ha u (mem_filter.mp hu).1).2

/-! ### The estimate -/

variable {r : ℕ} {N : ℝ}

/-- The kernel at a pair is bounded at any two cells that meet the two intervals. -/
theorem cellEntry_le (hcap : ∀ x y, 0 < x → x ≤ y → kernelKPlus auxF x y ≤ 1.001)
    (hr : 0 < r) (hr3 : 3 ∣ r) (hN : (r:ℝ) ≤ N) {u w i j : ℕ} (hu : 0 < u) (hw : 0 < w)
    (hu' : (u:ℝ) ≤ 4*N/3) (hw' : (w:ℝ) ≤ 4*N/3)
    (hi : i < 4*r/3+6) (hj : j < 4*r/3+6)
    (hui : cellOverlap (r/N) u i ≠ 0) (hwj : cellOverlap (r/N) w j ≠ 0) :
    100000*kernelKPlus auxF (pairingX N u w) (pairingY N u w) ≤
      cellEntry r (u % 6) (w % 6) i j := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hN' := hr'.trans_le hN
  have hρ' : (r:ℝ)/N ≤ 1 := (div_le_one hN').mpr hN
  have h₁ : lowDivisor (u % 6) (w % 6) = lowDivisor u w := by
    unfold lowDivisor
    rw [Nat.mod_mod_of_dvd _ (by norm_num), Nat.mod_mod_of_dvd _ (by norm_num)]
  rcases low_pair_cases hN' hu hw hu' hw' with h|⟨hg, h₃, -, -⟩
  · rw [h, mul_zero]; exact Nat.cast_nonneg _
  rw [cellEntry, h₁, Nat.mod_mod_of_dvd _ (by norm_num), Nat.mod_mod_of_dvd _ (by norm_num),
    ite_eq_right h₃, cellPair]
  have hd : 0 < lowDivisor u w := hg ▸ Nat.gcd_pos_of_pos_left w hu
  have hd' : (0:ℝ) < lowDivisor u w := by exact_mod_cast hd
  have e (c : ℕ) : (c:ℝ)/(N*u.gcd w) = c*(r/N)/((lowDivisor u w*r : ℕ):ℝ) := by
    rw [hg]; push_cast; field_simp
  have hcut : ((4*r/3 : ℕ):ℝ) = 4*r/3 := by
    obtain ⟨k, rfl⟩ := hr3
    rw [show 4*(3*k)/3 = 4*k by omega]; push_cast; ring
  have key {c l : ℕ} (hc : 0 < c) (hc' : (c:ℝ) ≤ 4*N/3) (h : cellOverlap (r/N) c l ≠ 0) :
      (c:ℝ)*(r/N) ∈ Set.Icc ((l-6 : ℕ):ℝ) ((min (l+1) (4*r/3) : ℕ):ℝ) := by
    obtain ⟨h₁, h₂⟩ := cellOverlap_support (by positivity) hρ' h
    constructor
    · rw [low_cast_sub]
      exact max_le (by positivity) (by exact_mod_cast h₁)
    · rw [Nat.cast_min, hcut]
      refine le_min (by exact_mod_cast h₂) ?_
      calc (c:ℝ)*(r/N) ≤ 4*N/3*(r/N) := by gcongr
        _ = _ := by field_simp
  have hq : r ≤ lowDivisor u w*r := Nat.le_mul_of_pos_left r hd
  rw [pairingX, pairingY, e, e, low_kernel_sort, min_comm, max_comm, ← low_kernel_sort]
  exact cellKernel_le hcap (by positivity) (by omega) (by omega) (by positivity) (by positivity)
    (key hu hu' hui) (key hw hw' hwj)

/-- The comparison of the cells at R₀ = r gives (20a) at every scale N ≥ r. -/
theorem low_cells (hcap : ∀ x y, 0 < x → x ≤ y → kernelKPlus auxF x y ≤ 1.001)
    (hr : 0 < r) (hr3 : 3 ∣ r) (h : LowCells r) (hN : (r:ℝ) ≤ N) {L : Finset ℕ} {a : ℕ → ℝ}
    (hL : ∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1)
    (hs : (∑ u ∈ L, a u)/N = 0.72) :
    (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w))/N^2 ≤
      0.403 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hN' := hr'.trans_le hN
  set ρ := (r:ℝ)/N with hρ
  have hρ₀ : 0 < ρ := div_pos hr' hN'
  have hρ₁ : ρ ≤ 1 := (div_le_one hN').mpr hN
  have hcut : ((4*r/3 : ℕ):ℝ) = 4*r/3 := by
    obtain ⟨k, rfl⟩ := hr3
    rw [show 4*(3*k)/3 = 4*k by omega]; push_cast; ring
  set M := 4*r/3+6 with hM
  let f (u w : ℕ) : ℝ := 100000*kernelKPlus auxF (pairingX N u w) (pairingY N u w)
  let A := cellMass ρ L a
  let R (p : ℕ × ℕ) : ℝ := ∑ p' ∈ range 6 ×ˢ range M, A p' * cellEntry r p.1 p'.1 p.2 p'.2
  have hone (u : ℕ) (hu : u ∈ L) : ∑ i ∈ range M, cellOverlap ρ u i = 6*ρ := by
    refine cellOverlap_sum hρ₀.le hρ₁ ?_
    rw [hcut]
    calc (u:ℝ)*ρ ≤ 4*N/3*ρ := mul_le_mul_of_nonneg_right (hL u hu).2.1 hρ₀.le
      _ = _ := by rw [hρ]; field_simp
  have hA (p : ℕ × ℕ) : A p ∈ Set.Icc (0:ℝ) 1 := cellMass_mem hρ₀.le (fun u hu => (hL u hu).2.2) p
  have htot : 25*∑ p ∈ range 6 ×ˢ range M, A p = (18*r*6 : ℕ) := by
    have := cellMass_sum (ρ := ρ) L a M fun _ => 1
    simp_rw [mul_one] at this
    rw [this, sum_congr rfl fun u hu => by rw [hone u hu], ← sum_mul,
      (div_eq_iff hN'.ne').mp hs, hρ]
    push_cast
    field_simp
    norm_num
  -- the inner optimization
  have hrow (p : ℕ × ℕ) (hp : p ∈ range 6 ×ˢ range M) : 25*R p ≤ cellClass r p.1 p.2 := by
    obtain ⟨t, ht⟩ := cellClass_dual r p.2 (mem_range.mp (mem_product.mp hp).1)
    have := low_select (range 6 ×ˢ range M) (fun p' => cellEntry r p.1 p'.1 p.2 p'.2) t
      fun p' _ => hA p'
    rw [ht, ← sum_product (f := fun p' => cellEntry r p.1 p'.1 p.2 p'.2 - t), Nat.cast_add,
      Nat.cast_mul, Nat.cast_mul 25, ← htot]
    push_cast at this ⊢
    linarith
  -- the outer optimization
  have hout : 25*(25*∑ p ∈ range 6 ×ˢ range M, A p * R p) ≤ lowCellValue r := by
    obtain ⟨t, ht⟩ := lowCellValue_dual r
    have h₁ := low_select (range 6 ×ˢ range M) (fun p => cellClass r p.1 p.2) t fun p _ => hA p
    have h₂ : 25*∑ p ∈ range 6 ×ˢ range M, A p * R p ≤
        ∑ p ∈ range 6 ×ˢ range M, A p * (cellClass r p.1 p.2 : ℕ) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hrow p hp) (hA p).1
    rw [ht, ← sum_product (f := fun p => cellClass r p.1 p.2 - t), Nat.cast_add, Nat.cast_mul,
      Nat.cast_mul 25, ← htot]
    push_cast at h₁ ⊢
    linarith
  -- the transport
  have hsum : ∑ p ∈ range 6 ×ˢ range M, A p * R p = ∑ u ∈ L, a u * ∑ i ∈ range M,
      cellOverlap ρ u i * ∑ w ∈ L, a w * ∑ j ∈ range M,
        cellOverlap ρ w j * cellEntry r (u % 6) (w % 6) i j := by
    rw [cellMass_sum]
    refine sum_congr rfl fun u _ => congrArg _ (sum_congr rfl fun i _ => congrArg _ ?_)
    exact cellMass_sum L a M fun p' => (cellEntry r (u % 6) p'.1 i p'.2 : ℝ)
  have htrans : (6*ρ)^2*∑ u ∈ L, ∑ w ∈ L, a u*a w*f u w ≤ ∑ p ∈ range 6 ×ˢ range M, A p * R p := by
    rw [hsum, mul_sum]
    refine sum_le_sum fun u hu => ?_
    have e : (6*ρ)^2*∑ w ∈ L, a u*a w*f u w = a u * ∑ i ∈ range M, cellOverlap ρ u i *
        ∑ w ∈ L, a w * ∑ j ∈ range M, cellOverlap ρ w j * f u w := by
      rw [← sum_mul, hone u hu, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun w hw => ?_
      rw [← sum_mul, hone w hw]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (hL u hu).2.2.1
    rcases eq_or_ne (cellOverlap ρ u i) 0 with h₀|h₀
    · rw [h₀, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun w hw => ?_) (cellOverlap_nonneg hρ₀.le _ _)
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (hL w hw).2.2.1
    rcases eq_or_ne (cellOverlap ρ w j) 0 with h₁|h₁
    · rw [h₁, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (cellEntry_le hcap hr hr3 hN (hL u hu).1 (hL w hw).1
      (hL u hu).2.1 (hL w hw).2.1 (mem_range.mp hi) (mem_range.mp hj) h₀ h₁)
      (cellOverlap_nonneg hρ₀.le _ _)
  have hval : (lowCellValue r : ℝ) ≤ 40300*(25^2*36*r^2) := by exact_mod_cast h
  have e : ∑ u ∈ L, ∑ w ∈ L, a u*a w*f u w = 100000*
      ∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w) := by
    simp only [f, mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => by ring
  rw [e] at htrans
  set S := ∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w)
  have h₁ : 25*(25*((6*ρ)^2*(100000*S))) ≤ 40300*(25^2*36*r^2) := by linarith
  have h₂ : 25*(25*((6*ρ)^2*(100000*S))) = 25^2*36*r^2*(100000*(S/N^2)) := by
    rw [hρ]; field_simp; ring
  rw [h₂] at h₁
  have h₃ : (0:ℝ) < 25^2*36*r^2 := by positivity
  have := le_of_mul_le_mul_left (h₁.trans_eq (mul_comm _ _)) h₃
  linarith

end LonelyRunner.Gain55
