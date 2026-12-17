module

public import Gain55.LatticeMixedFinite
public import Gain55.LatticeMixedTransport

@[expose] public section

/-!
The estimates (20b) of §6 for every m ≥ 9, from the profile bounds (6), (7) and the two finite
comparisons `MixedFinite` (m ≤ 2215) and `MixedContinuous` (m ≥ 2216) of grids.cpp.
-/

open Finset MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55

/-! ### Large sizes -/

/-- The square number (i,j) of side 1/R. The second coordinate starts at 4/(3g) - 1.5/R. -/
def mixMesh (R g i j : ℕ) : Set (ℝ × ℝ) :=
  Set.Ico (i/R:ℝ) ((i+1)/R) ×ˢ Set.Ico (4/(3*g)+(j-3/2)/R:ℝ) (4/(3*g)+(j-1/2)/R)

private theorem mixMesh_volume {R : ℕ} (hR : 0 < R) (g i j : ℕ) :
    volume.real (mixMesh R g i j) = 1/R^2 := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  rw [mixMesh, Measure.volume_eq_prod, measureReal_prod_prod, measureReal_def, measureReal_def,
    Real.volume_Ico, Real.volume_Ico, ENNReal.toReal_ofReal, ENNReal.toReal_ofReal]
  · field_simp; ring
  · rw [add_sub_add_left_eq_sub, ← sub_div]; exact div_nonneg (by linarith) hR'.le
  · rw [← sub_div]; exact div_nonneg (by linarith) hR'.le

/-- The step function on the mesh given by the integer bounds. -/
def mixStep (c : MixColumn) (R g : ℕ) (z : ℝ × ℝ) : ℝ :=
  ∑ p ∈ range ((8*R/g+14)/6) ×ˢ range ((12*R+23-8*R/g)/6),
    (mixMesh R g p.1 p.2).indicator (fun _ => (mixSquare c R g p.1 p.2 : ℝ)/100000) z

private theorem mixMesh_measurable (R g i j : ℕ) : MeasurableSet (mixMesh R g i j) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem mixMesh_integrable {R : ℕ} (hR : 0 < R) (g i j : ℕ) (b : ℝ) :
    Integrable ((mixMesh R g i j).indicator fun _ => b) := by
  refine (integrable_indicator_iff (mixMesh_measurable R g i j)).mpr (integrableOn_const ?_)
  intro h
  have := mixMesh_volume hR g i j
  rw [measureReal_def, h, ENNReal.toReal_top] at this
  have : (0:ℝ) < 1/R^2 := by positivity
  linarith

private theorem mixStep_integral {R : ℕ} (hR : 0 < R) (c : MixColumn) (g : ℕ) :
    ∫ z, mixStep c R g z = (mixSum (fun i => mixSum (fun j => mixSquare c R g i j)
      ((12*R+23-8*R/g)/6)) ((8*R/g+14)/6) : ℕ)/100000/R^2 := by
  unfold mixStep
  rw [integral_finsetSum _ fun p _ => mixMesh_integrable hR g p.1 p.2 _]
  simp only [integral_indicator_const _ (mixMesh_measurable R g _ _), mixMesh_volume hR, mixSum_eq]
  rw [sum_product]
  push_cast
  simp only [sum_div, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- A summand is bounded by the step function at every point within 1.5/N. -/
private theorem mixStep_ge {c : MixColumn} (h : MixTable c.table) {R g : ℕ} (hR : 0 < R)
    (hg : 0 < g) (hgR : g ∣ 8*R) {N : ℝ} (hN : R ≤ N) {p : ℕ × ℕ} (hp : p ∈ mixPairs N g)
    {z : ℝ × ℝ} (hz₁ : 0 < z.1) (h₁ : z.1 ∈ Set.Ico ((p.1-3/2)/N) ((p.1+3/2)/N))
    (h₂ : z.2 ∈ Set.Ico ((p.2-3/2)/N) ((p.2+3/2)/N)) :
    mixExcess c (p.1/N) (p.2/N) ≤ mixStep c R g z := by
  obtain ⟨hp0,_,hp₁,hp₂,hp₃⟩ := mem_mixPairs.mp hp
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hN0 : 0 < N := hR'.trans_le hN
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  obtain ⟨k,hk⟩ := hgR
  have hcut : 8*R/g = k := by rw [hk, Nat.mul_div_cancel_left _ hg]
  have hkR : (g:ℝ)*k = 8*R := by exact_mod_cast hk.symm
  have hkg : 4/(3*(g:ℝ)) = k/(6*R) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
  have hk0 : 0 < k := by
    by_contra! h0
    have : k = 0 := by omega
    subst this; omega
  have hk8 : k ≤ 8*R := by rw [hk]; exact Nat.le_mul_of_pos_left k hg
  -- the coordinates in units of 1/(6R)
  set α := 6*R*(p.1/N) with hα
  set β := 6*R*(p.2/N) with hβ
  set ζ := 6*R*z.1 with hζ
  set η := 6*R*z.2 with hη
  have hα0 : 0 < α := by have : (0:ℝ) < p.1 := by exact_mod_cast hp0
                         positivity
  have hαk : α ≤ k := by
    have : (p.1:ℝ)/N ≤ 4/(3*g) := by rw [div_le_div_iff₀ hN0 (by positivity)]; exact hp₁
    rw [hkg, le_div_iff₀ (by positivity)] at this
    linarith
  have hβk : k < β := by
    have : 4/(3*g) < (p.2:ℝ)/N := by rw [div_lt_div_iff₀ (by positivity) hN0]; exact hp₂
    rw [hkg, div_lt_iff₀ (by positivity)] at this
    linarith
  have hβR : β < 12*R := by
    have : (p.2:ℝ)/N < 2 := by rw [div_lt_iff₀ hN0]; exact hp₃
    have := mul_lt_mul_of_pos_left this (by positivity : (0:ℝ) < 6*R)
    linarith
  have hrad : 6*(R:ℝ)*(3/2/N) ≤ 9 := by
    rw [← mul_div_assoc, div_le_iff₀ hN0]; linarith
  have near {u w : ℝ} (hu : w ∈ Set.Ico ((u-3/2)/N) ((u+3/2)/N)) :
      6*R*(u/N) - 9 ≤ 6*R*w ∧ 6*R*w < 6*R*(u/N) + 9 := by
    obtain ⟨hl,hr⟩ := hu
    rw [sub_div] at hl
    rw [add_div] at hr
    have hl' := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 6*R)
    have hr' := mul_lt_mul_of_pos_left hr (by positivity : (0:ℝ) < 6*R)
    rw [mul_sub] at hl'
    rw [mul_add] at hr'
    constructor <;> linarith
  obtain ⟨n₁,n₂⟩ := near h₁
  obtain ⟨n₃,n₄⟩ := near h₂
  rw [← hα, ← hζ] at n₁ n₂
  rw [← hβ, ← hη] at n₃ n₄
  have hζ0 : 0 < ζ := by positivity
  -- the square containing z
  obtain ⟨i,hi⟩ : ∃ i, i = ⌊ζ/6⌋₊ := ⟨_,rfl⟩
  obtain ⟨j,hj⟩ : ∃ j, j = ⌊(η-k+9)/6⌋₊ := ⟨_,rfl⟩
  have i₁ : 6*(i:ℝ) ≤ ζ := by
    have := Nat.floor_le (by positivity : 0 ≤ ζ/6)
    rw [← hi] at this; linarith
  have i₂ : ζ < 6*(i:ℝ)+6 := by
    have := Nat.lt_floor_add_one (ζ/6)
    rw [← hi] at this; linarith
  have j₁ : 6*(j:ℝ) ≤ η-k+9 := by
    have := Nat.floor_le (by linarith : 0 ≤ (η-k+9)/6)
    rw [← hj] at this; linarith
  have j₂ : η-k+9 < 6*(j:ℝ)+6 := by
    have := Nat.lt_floor_add_one ((η-k+9)/6)
    rw [← hj] at this; linarith
  have iR : 6*i < k+9 := by
    have : 6*(i:ℝ) < k+9 := by linarith
    exact_mod_cast this
  have jR : 6*j+k < 12*R+18 := by
    have : 6*(j:ℝ)+k < 12*R+18 := by linarith
    exact_mod_cast this
  have hmem : (i,j) ∈ range ((8*R/g+14)/6) ×ˢ range ((12*R+23-8*R/g)/6) := by
    rw [hcut, mem_product, mem_range, mem_range]
    constructor <;> dsimp only <;> omega
  have hz : z ∈ mixMesh R g i j := by
    have e₁ : z.1 = ζ/(6*R) := by rw [hζ]; field_simp
    have e₂ : z.2 = η/(6*R) := by rw [hη]; field_simp
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rw [e₁, show (i:ℝ)/R = 6*i/(6*R) by field_simp]
      exact div_le_div_of_nonneg_right i₁ (by positivity)
    · rw [e₁, show ((i:ℝ)+1)/R = (6*i+6)/(6*R) by field_simp]
      exact div_lt_div_of_pos_right i₂ (by positivity)
    · rw [e₂, hkg, show (k:ℝ)/(6*R)+(j-3/2)/R = (k+6*j-9)/(6*R) by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [e₂, hkg, show (k:ℝ)/(6*R)+(j-1/2)/R = (k+6*j-3)/(6*R) by field_simp; ring]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
  refine le_trans ?_ (single_le_sum (f := fun p : ℕ × ℕ => (mixMesh R g p.1 p.2).indicator
    (fun _ => (mixSquare c R g p.1 p.2 : ℝ)/100000) z)
    (fun p _ => Set.indicator_nonneg (fun _ _ => by positivity) z) hmem)
  rw [Set.indicator_of_mem hz]
  -- the bound on the enlarged rectangle
  have eα : (p.1:ℝ)/N = α/(6*R:ℕ) := by rw [hα]; push_cast; field_simp
  have eβ : (p.2:ℝ)/N = β/(6*R:ℕ) := by rw [hβ]; push_cast; field_simp
  have hQ : (0:ℝ) < (6*R:ℕ) := by exact_mod_cast (by omega : 0 < 6*R)
  have tsub_le {m n : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h : (m:ℝ) ≤ t+n) : ((m-n:ℕ):ℝ) ≤ t := by
    rcases le_total m n with hmn|hmn
    · rw [Nat.sub_eq_zero_of_le hmn]; simpa using h0
    · rw [Nat.cast_sub hmn]; linarith
  have hb := mixCell_bound h (Q := 6*R) (x := 6*i-9) (X := min k (6*i+15))
    (y := max k (k+6*j-18)) (Y := min (12*R) (k+6*j+6)) (ξ := p.1/N) (η := p.2/N) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by positivity) ?_ ?_ ?_ ?_ ?_
  · refine max_le (by positivity) ?_
    refine (sub_le_sub_right hb _).trans ?_
    rw [← sub_div, mixSquare, hcut]
    gcongr
    rw [sub_le_iff_le_add]
    exact_mod_cast le_tsub_add
  · rw [eα]
    gcongr
    exact tsub_le hα0.le (by push_cast; linarith)
  · rw [eα]
    gcongr
    push_cast
    exact le_min hαk (by linarith)
  · rw [eβ]
    gcongr
    push_cast
    exact max_le hβk.le (tsub_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      (by push_cast; linarith))
  · rw [eβ]
    gcongr
    push_cast
    exact le_min hβR.le (by linarith)
  · rw [eα, eβ, ← mul_div_assoc, ← add_div, div_le_iff₀ hQ]
    push_cast
    have : (k:ℝ) ≤ 8*R := by exact_mod_cast hk8
    linarith

/-- The transport and the mesh: for N ≥ R the coprime sum is at most 2/3 of the step integral. -/
theorem mixContinuous_bound {c : MixColumn} (h : MixTable c.table) {R : ℕ} (hR : 0 < R)
    (hgR : ∀ g < c.rects, g+1 ∣ 8*R) {N : ℝ} (hN : R ≤ N) :
    mixCoprime c N/N^2 ≤ 2/3*(mixContinuous c R/100000/R^2) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by exact_mod_cast hR) hN
  rw [mixCoprime, sum_div, mixContinuous, mixSum_eq]
  push_cast
  rw [sum_div, sum_div, mul_sum]
  refine sum_le_sum fun g hg => ?_
  rw [← mixStep_integral hR c (g+1)]
  refine mixed_transport hN0 (fun p hp => ?_) ?_ (fun z => ?_) fun p hp z hz₁ _ h₁ h₂ =>
    mixStep_ge h hR (Nat.succ_pos g) (hgR g (mem_range.mp hg)) hN hp hz₁ h₁ h₂
  · obtain ⟨h0,hc,h₁,h₂,_⟩ := mem_mixPairs.mp hp
    refine ⟨h0, ?_, hc⟩
    have : (0:ℝ) < p.2 := by
      by_contra! h'
      have : (p.2:ℝ)*(3*(g+1:ℕ)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h' (by positivity)
      linarith
    exact_mod_cast this
  · exact integrable_finsetSum _ fun p _ => mixMesh_integrable hR (g+1) p.1 p.2 _
  · exact sum_nonneg fun p _ => Set.indicator_nonneg (fun _ _ => by positivity) z

/-! ### The estimates (20b) -/

/-- The excess sum of a column at N ≥ R₀, from the comparison with mesh 1/R₀. -/
theorem mixed_large {c : MixColumn} (hc : c ∈ mixColumns) {R : ℕ} (hR : 0 < R) (h105 : 105 ∣ R)
    (hcomp : MixedContinuousAt R) {N : ℝ} (hN : R ≤ N) :
    mixCoprime c N/N^2 ≤ c.goal/100000 := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  refine (mixContinuous_bound (mixColumns_tables c hc) hR (fun g hg => ?_) hN).trans ?_
  · have := (mixColumns_rects c hc).2.1
    obtain ⟨r,rfl⟩ := h105
    have : g < 7 := by omega
    interval_cases g <;> omega
  · have : (2:ℝ)*mixContinuous c R ≤ 3*R^2*c.goal := by exact_mod_cast hcomp c hc
    rw [div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- The excess sum of a column at m speeds, from the comparison *finite*. -/
theorem mixed_small {c : MixColumn} (hc : c ∈ mixColumns) {m : ℕ} (hm : 0 < m)
    (hcomp : MixedFiniteAt m) {N : ℝ} (hN : N = m/1.055) :
    mixCoprime c N/N^2 ≤ c.goal/100000 + 0.05/N := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have e : N = (200*m:ℕ)/211 := by rw [hN]; push_cast; field_simp; norm_num
  have hN0 : 0 < N := by rw [e]; positivity
  have hb := mixFinite_bound (mixColumns_tables c hc) hm
  rw [← e] at hb
  have hf : (211:ℝ)^2*mixFinite c m ≤ c.goal*(200*m)^2 + 5000*(211*(200*m)) := by
    exact_mod_cast hcomp c hc
  have e' : (200:ℝ)*m = 211*N := by rw [e]; push_cast; field_simp
  rw [e'] at hf
  have hf' : (mixFinite c m : ℝ) ≤ c.goal*N^2 + 5000*N := by linarith
  rw [div_le_iff₀ (by positivity)]
  refine hb.trans ?_
  rw [show (c.goal/100000 + 0.05/N)*N^2 = (c.goal*N^2 + 5000*N)/100000 by field_simp; ring]
  gcongr

/-- (20b) for one column and every m ≥ 9. -/
theorem mixed_column (h₁ : MixedFinite) (h₂ : MixedContinuous) {c : MixColumn} (hc : c ∈ mixColumns)
    (hy : ∀ x y, 0 < x → x ≤ 4/3 → 2 ≤ y →
      pairingR (tableProfile c.table) 1 1 x y ≤ c.floor/100000)
    {m : ℕ} {N : ℝ} {U L : Finset ℕ} (hm : 9 ≤ m) (hN : N = m/1.055)
    (hU : ∀ u ∈ U, 4*N/3 < (u:ℝ)) (hL : ∀ w ∈ L, 0 < w ∧ (w:ℝ) ≤ 4*N/3) :
    (∑ u ∈ U, ∑ w ∈ L, max 0 (pairingR (tableProfile c.table) 1 1 (pairingX N u w)
      (pairingY N u w) - c.floor/100000))/N^2 ≤ c.goal/100000 + 0.05/N := by
  have hm' : (9:ℝ) ≤ m := by exact_mod_cast hm
  have hN0 : 0 < N := by rw [hN]; positivity
  refine (div_le_div_of_nonneg_right (mixed_le_coprime hc hN0 hy hU hL) (by positivity)).trans ?_
  rcases le_or_gt m 2215 with h|h
  · exact mixed_small hc (by omega) (h₁ m (mem_Icc.mpr ⟨hm,h⟩)) hN
  · have : (2216:ℝ) ≤ m := by exact_mod_cast h
    have hR : ((2100:ℕ):ℝ) ≤ N := by
      rw [hN, le_div_iff₀ (by norm_num)]; norm_num; linarith
    have h0 : 0 < 0.05/N := by positivity
    linarith [mixed_large hc (by norm_num) (by norm_num) h₂ hR]

/-- The field *mixed* of `LatticeBounds`: (20b) for the main profile. -/
theorem lattice_mixed (h₁ : MixedFinite) (h₂ : MixedContinuous) (hF : MainBounds mainF) :
    ∀ (m : ℕ) (N : ℝ) (U L : Finset ℕ), 9 ≤ m → N = m/1.055 →
    (∀ u ∈ U, 4*N/3 < (u:ℝ)) → (∀ w ∈ L, 0 < w ∧ (w:ℝ) ≤ 4*N/3) → ∀ c ∈ mixedColumns,
    (∑ u ∈ U, ∑ w ∈ L, max 0 (pairingR mainF 1 1 (pairingX N u w) (pairingY N u w) - c.1))/N^2 ≤
      c.2 + 0.05/N := by
  intro m N U L hm hN hU hL c hc
  have key (f e : ℕ) (hf : (40000:ℝ) ≤ f)
      (hmem : (⟨mainTable, f, e, 7⟩ : MixColumn) ∈ mixColumns) :=
    mixed_column h₁ h₂ hmem (fun x y hx hx' hy => (hF.mixed x y hx hx' hy).trans (by
      dsimp only; linarith)) hm hN hU hL
  simp only [mixedColumns, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl
  · convert key 55000 1000 (by norm_num) (by simp [mixColumns]) using 3 <;> norm_num [mainF]
  · convert key 60000 450 (by norm_num) (by simp [mixColumns]) using 3 <;> norm_num [mainF]
  · convert key 65000 160 (by norm_num) (by simp [mixColumns]) using 3 <;> norm_num [mainF]
  · convert key 70000 30 (by norm_num) (by simp [mixColumns]) using 3 <;> norm_num [mainF]

/-- The field *auxMixed* of `LatticeBounds`: (20b) for the auxiliary profile. -/
theorem lattice_auxMixed (h₁ : MixedFinite) (h₂ : MixedContinuous) (hA : AuxBounds auxF) :
    ∀ (m : ℕ) (N : ℝ) (U L : Finset ℕ), 9 ≤ m → N = m/1.055 →
    (∀ u ∈ U, 4*N/3 < (u:ℝ)) → (∀ w ∈ L, 0 < w ∧ (w:ℝ) ≤ 4*N/3) →
    (∑ u ∈ U, ∑ w ∈ L, max 0 (pairingR auxF 1 1 (pairingX N u w) (pairingY N u w) - 0.58))/N^2 ≤
      0.0075 + 0.05/N := by
  intro m N U L hm hN hU hL
  have key := mixed_column (c := ⟨auxTable, 58000, 750, 4⟩) h₁ h₂ (by simp [mixColumns])
    (fun x y hx hx' hy => (hA.mixed x y hx hx' hy).trans (by norm_num)) hm hN hU hL
  convert key using 3 <;> norm_num [auxF]

end LonelyRunner.Gain55
