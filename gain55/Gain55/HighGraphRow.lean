module

public import Gain55.HighDefs
public import Gain55.ExteriorChecks

@[expose] public section

/-!
The row bound (23) for a high primary integer and low partners. At most two values of the gcd
give entries above the baseline, and each is shared by few low partners.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n x y : ℝ} {u w g : ℕ} {L : Finset ℕ}

/-- The main profile has mass one. -/
theorem highGraph_profile : PairingProfile mainF 1 := by
  have h := tableProfile_pairing mainTable_valid
  rwa [ext_main_mass] at h

/-- When 3x + y ≤ 4 only j = 1 contributes. A positive entry forces y < 2 < 3x + y. -/
theorem highGraph_single (hx : 0 < x) (hy : 0 < y) (h4 : 3*x+y ≤ 4)
    (hR : 0 < pairingR mainF 1 1 x y) :
    y < 2 ∧ 2 < 3*x+y ∧ pairingR mainF 1 1 x y ≤ (1 - mainF ((2-y)/x - 1))/y := by
  have hF := highGraph_profile
  have he : pairingR mainF 1 1 x y = max 0 (mainF ((2+y-x)/x) -
      max (mainF ((2-y)/x - 1)) ((x+y-2)/x))/y := by
    rw [pairingR_eq_sum (M := 1) hF hx (by norm_num; exact h4), sum_range_one, pairingH]
    norm_num
    rw [show (2-y-x)/x = (2-y)/x - 1 by field_simp]
    field_simp
  rw [he] at hR ⊢
  have hm : 0 < max 0 (mainF ((2+y-x)/x) - max (mainF ((2-y)/x - 1)) ((x+y-2)/x)) := by
    by_contra! h
    exact absurd hR (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg h hy.le))
  have hd := (lt_max_iff.mp hm).resolve_left (lt_irrefl _)
  have h1 := (hF.range ((2+y-x)/x)).2
  have ha := le_max_left (mainF ((2-y)/x - 1)) ((x+y-2)/x)
  have hb := le_max_right (mainF ((2-y)/x - 1)) ((x+y-2)/x)
  refine ⟨?_, ?_, ?_⟩
  · have h : (x+y-2)/x < 1 := by linarith
    rw [div_lt_one hx] at h
    linarith
  · by_contra! h
    have h2 : 2 ≤ (2-y)/x - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hx]; linarith
    linarith [hF.right _ h2]
  · refine div_le_div_of_nonneg_right (max_le ?_ (by linarith)) hy.le
    linarith [(hF.range ((2-y)/x - 1)).2]

/-- The coordinates in terms of V = u/n and g = gcd(u,w). -/
theorem highGraph_coords (n : ℝ) (u w : ℕ) :
    pairingX n u w = w/n/(u.gcd w) ∧ pairingY n u w = u/n/(u.gcd w) := by
  unfold pairingX pairingY
  constructor <;> rw [div_div]

/-- A positive entry at a low partner with a large gcd g has 0 < 2g - V < 4. -/
theorem highGraph_gcd (hn : 0 < n) (hu : 0 < u) (hw : 0 < w) (hw' : (w:ℝ) ≤ 4*n/3)
    (hg : u/n + 4 ≤ 4*(u.gcd w : ℝ))
    (hR : 0 < pairingR mainF 1 1 (pairingX n u w) (pairingY n u w)) :
    u/n < 2*(u.gcd w : ℝ) ∧ 2*(u.gcd w : ℝ) < u/n + 4 ∧
      pairingR mainF 1 1 (pairingX n u w) (pairingY n u w) ≤
        u.gcd w/(u/n) * (1 - mainF (3/4*(2*(u.gcd w : ℝ) - u/n) - 1)) := by
  have hG : (0:ℝ) < u.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_left w hu
  obtain ⟨hx, hy⟩ := pairing_xy_pos hn hu hw
  have hwn : (w:ℝ)/n ≤ 4/3 := by rw [div_le_iff₀ hn]; linarith
  have hw0 : 0 < (w:ℝ)/n := by positivity
  have hu0 : 0 < (u:ℝ)/n := by positivity
  obtain ⟨ex, ey⟩ := highGraph_coords n u w
  rw [ex] at hR hx ⊢
  rw [ey] at hR hy ⊢
  set G : ℝ := (u.gcd w : ℝ)
  set W : ℝ := (w:ℝ)/n
  set U : ℝ := (u:ℝ)/n
  have e3 : 3*(W/G) + U/G = (3*W+U)/G := by ring
  obtain ⟨h1, h2, h3⟩ := highGraph_single hx hy
    (by rw [e3, div_le_iff₀ hG]; linarith) hR
  rw [div_lt_iff₀ hG] at h1
  rw [e3, lt_div_iff₀ hG] at h2
  refine ⟨h1, by linarith, h3.trans ?_⟩
  have e4 : (2 - U/G)/(W/G) = (2*G-U)/W := by field_simp
  have hmono : mainF (3/4*(2*G-U) - 1) ≤ mainF ((2 - U/G)/(W/G) - 1) := by
    refine highGraph_profile.mono (sub_le_sub_right ?_ 1)
    rw [e4, le_div_iff₀ hw0]
    nlinarith [mul_nonneg (sub_pos.mpr h1).le (sub_nonneg.mpr hwn)]
  rw [div_div_eq_mul_div, mul_comm, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The integers g with 0 < 2g - V < 4 are the first one above V/2 and its successor. -/
theorem highGraph_two {v : ℝ} (hv : 0 ≤ v) (h1 : v < 2*(g:ℝ)) (h2 : 2*(g:ℝ) < v+4) :
    g = ⌊v/2⌋₊+1 ∨ g = ⌊v/2⌋₊+2 ∧ 2 < 2*(g:ℝ) - v := by
  have ha := Nat.floor_le (show 0 ≤ v/2 by positivity)
  have hb := Nat.lt_floor_add_one (v/2)
  have hlo : ⌊v/2⌋₊ < g := by
    have : (⌊v/2⌋₊:ℝ) < g := by linarith
    exact_mod_cast this
  have hhi : g < ⌊v/2⌋₊+3 := by
    have : (g:ℝ) < ⌊v/2⌋₊+3 := by linarith
    exact_mod_cast this
  rcases (show g = ⌊v/2⌋₊+1 ∨ g = ⌊v/2⌋₊+2 by omega) with h|h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    rw [h]; push_cast; linarith

/-- At most 4n/(3g) low integers are divisible by g. -/
theorem highGraph_count (hn : 0 < n) (hg : 0 < g)
    (hL : ∀ w ∈ L, 0 < w ∧ (w:ℝ) ≤ 4*n/3) : ((L.filter (g ∣ ·)).card : ℝ)/n ≤ 4/3/g := by
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  have hs : L.filter (g ∣ ·) ⊆ (Ioc 0 ⌊4*n/3/g⌋₊).image (g * ·) := by
    intro w hw
    obtain ⟨hw, k, rfl⟩ := mem_filter.mp hw
    obtain ⟨h0, h1⟩ := hL _ hw
    refine mem_image.mpr ⟨k, mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left h0, Nat.le_floor ?_⟩, rfl⟩
    rw [le_div_iff₀ hg']
    push_cast at h1
    linarith
  have hc := (card_le_card hs).trans card_image_le
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  have hc' : ((L.filter (g ∣ ·)).card : ℝ) ≤ 4*n/3/g :=
    (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  rw [div_le_iff₀ hn]
  exact hc'.trans_eq (by ring)

/-- One entry of (23). Only the two gcds of `highGraph_two` exceed the baseline. -/
private theorem highGraph_entry (hn : 0 < n) (hu : 4*n/3 < (u:ℝ)) (hw : 0 < w)
    (hw' : (w:ℝ) ≤ 4*n/3) :
    pairingR mainF 1 1 (pairingX n u w) (pairingY n u w) ≤ (1/4 + 1.8/(u/n)) +
      (if ⌊(u:ℝ)/n/2⌋₊+1 ∣ w then 1/2*((⌊(u:ℝ)/n/2⌋₊+1 : ℕ):ℝ)/(u/n) else 0) +
      (if ⌊(u:ℝ)/n/2⌋₊+2 ∣ w then 0.09*((⌊(u:ℝ)/n/2⌋₊+2 : ℕ):ℝ)/(u/n) else 0) := by
  have hu' : 0 < u := by
    have : (0:ℝ) < u := lt_trans (by positivity) hu
    exact_mod_cast this
  have hG : (0:ℝ) < u.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_left w hu'
  have hv : 0 < (u:ℝ)/n := by positivity
  have i1 : 0 ≤ (if ⌊(u:ℝ)/n/2⌋₊+1 ∣ w then
      1/2*((⌊(u:ℝ)/n/2⌋₊+1 : ℕ):ℝ)/(u/n) else 0) := by split_ifs <;> positivity
  have i2 : 0 ≤ (if ⌊(u:ℝ)/n/2⌋₊+2 ∣ w then
      0.09*((⌊(u:ℝ)/n/2⌋₊+2 : ℕ):ℝ)/(u/n) else 0) := by split_ifs <;> positivity
  obtain ⟨hx, hy⟩ := pairing_xy_pos hn hu' hw
  have hdvd := Nat.gcd_dvd_right u w
  rcases le_total (4*(u.gcd w : ℝ)) (u/n+4) with hg|hg
  · have h := ext_main_row hx hy
    change pairingR mainF 1 1 _ _ ≤ _ at h
    obtain ⟨ex, ey⟩ := highGraph_coords n u w
    have hwn : (w:ℝ)/n ≤ 4/3 := by rw [div_le_iff₀ hn]; linarith
    have hb : (3/5*pairingX n u w+1)/pairingY n u w ≤ 1/4 + 1.8/(u/n) := by
      rw [ex, ey]
      set G : ℝ := (u.gcd w : ℝ)
      set v : ℝ := (u:ℝ)/n
      rw [show (3/5*((w:ℝ)/n/G)+1)/(v/G) = (3/5*((w:ℝ)/n)+G)/v by field_simp,
        show 1/4+1.8/v = (v/4+1.8)/v by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hv.le
    linarith
  · by_cases hR : 0 < pairingR mainF 1 1 (pairingX n u w) (pairingY n u w)
    · obtain ⟨h1, h2, h3⟩ := highGraph_gcd hn hu' hw hw' hg hR
      have hbase : 1/2*((u.gcd w : ℝ)/(u/n)) ≤ 1/4 + 1.8/(u/n) := by
        set v : ℝ := (u:ℝ)/n
        rw [show 1/4+1.8/v = (v/4+1.8)/v by field_simp, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hv.le
      have hq : 0 < (u.gcd w : ℝ)/(u/n) := by positivity
      rcases highGraph_two hv.le h1 h2 with h|⟨h, h5⟩
      · rw [← h, ite_eq_left hdvd] at i1 ⊢
        have hr := mul_le_mul_of_nonneg_left (a := (u.gcd w : ℝ)/(u/n)) (sub_le_self 1
          (highGraph_profile.range (3/4*(2*(u.gcd w : ℝ) - u/n) - 1)).1) hq.le
        rw [mul_div_assoc]
        linarith
      · rw [← h, ite_eq_left hdvd] at i2 ⊢
        have hm : 0.41 ≤ mainF (3/4*(2*(u.gcd w : ℝ) - u/n) - 1) :=
          ext_main_half.trans (highGraph_profile.mono (by linarith))
        have hr := mul_le_mul_of_nonneg_left (a := (u.gcd w : ℝ)/(u/n)) (sub_le_sub_left hm 1) hq.le
        rw [mul_div_assoc (0.09:ℝ)]
        linarith
    · have : 0 ≤ 1/4 + 1.8/((u:ℝ)/n) := by positivity
      linarith

/-- (23). The row of a high integer u over low partners, with V = u/n. -/
theorem highGraph_row (hn : 0 < n) (hu : 4*n/3 < (u:ℝ))
    (hL : ∀ w ∈ L, 0 < w ∧ (w:ℝ) ≤ 4*n/3) :
    (∑ w ∈ L, pairingR mainF 1 1 (pairingX n u w) (pairingY n u w))/n ≤
      (1/4 + 1.8/(u/n)) * fracN n L + 0.80/(u/n) := by
  have hv : 0 < (u:ℝ)/n := div_pos (lt_trans (by positivity) hu) hn
  have h := sum_le_sum fun w hw => highGraph_entry hn hu (hL w hw).1 (hL w hw).2
  set a := ⌊(u:ℝ)/n/2⌋₊
  set v := (u:ℝ)/n
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at h
  have c1 := highGraph_count (g := a+1) hn (Nat.succ_pos _) hL
  have c2 := highGraph_count (g := a+2) hn (Nat.succ_pos _) hL
  have p1 : (0:ℝ) < (a+1 : ℕ) := by exact_mod_cast Nat.succ_pos _
  have p2 : (0:ℝ) < (a+2 : ℕ) := by exact_mod_cast Nat.succ_pos _
  rw [le_div_iff₀ p1] at c1
  rw [le_div_iff₀ p2] at c2
  refine (div_le_div_of_nonneg_right h hn.le).trans ?_
  have q1 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ 1/2/v by positivity)
  have q2 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ 0.09/v by positivity)
  have e : 1/2/v*(4/3) + 0.09/v*(4/3) ≤ 0.80/v := by
    rw [show 1/2/v*(4/3) + 0.09/v*(4/3) = (1/2*(4/3) + 0.09*(4/3))/v by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hv.le
  unfold fracN
  calc _ = (1/4+1.8/v)*((L.card:ℝ)/n) +
        (1/2/v*((((L.filter (a+1 ∣ ·)).card:ℝ)/n)*(a+1 : ℕ)) +
          0.09/v*((((L.filter (a+2 ∣ ·)).card:ℝ)/n)*(a+2 : ℕ))) := by ring
    _ ≤ _ := by linarith

end LonelyRunner.Gain55
