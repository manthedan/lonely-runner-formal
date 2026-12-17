module

public import Gain55.LatticeMixedKernel

@[expose] public section

/-!
Section 10, "Mixed pairs": the range of the divisor g, the reduction to coprime pairs and the sizes
9 ≤ m ≤ 2215 of (20b), which follow from the finite comparison `MixedFinite`.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

variable {a : List ℕ} {N : ℝ}

/-! ### The range of g -/

/-- For small x only j = 1 is possible, and R ≤ 1/(2-x) by F(t) ≥ 0.4t. -/
theorem MixTable.small_row (h : MixTable a) {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 4/7) (hy : 0 < y)
    (hy' : y ≤ 2) : pairingR (tableProfile a) 1 1 x y ≤ 1/(2-x) := by
  have hF := h.profile
  have h2 : 0 < 2-x := by linarith
  have e : pairingR (tableProfile a) 1 1 x y = max 0 (tableProfile a ((2+y-x)/x) -
      max (tableProfile a ((2-y-x)/x)) (1*(x+y-2)/(1*x)))/y := by
    rw [pairingR_eq_sum hF hx (M := 1) (by norm_num; linarith), sum_range_one, pairingH]
    norm_num
    field_simp
  have h1 := (hF.range ((2+y-x)/x)).2
  have h3 := le_max_left (tableProfile a ((2-y-x)/x)) (1*(x+y-2)/(1*x))
  have h0 := (hF.range ((2-y-x)/x)).1
  rw [e, div_le_div_iff₀ hy h2, max_mul_of_nonneg _ _ h2.le, zero_mul, one_mul y]
  generalize tableProfile a ((2+y-x)/x) = A at h1 ⊢
  generalize max (tableProfile a ((2-y-x)/x)) (1*(x+y-2)/(1*x)) = M at h3 ⊢
  refine max_le hy.le ?_
  rcases le_or_gt (2-x) y with hb|hb
  · nlinarith
  set t := (2-y-x)/x with ht
  have ht' : t*x = 2-y-x := by rw [ht]; field_simp
  have ht0 : 0 < t := div_pos (by linarith) hx
  rcases le_or_gt 2 t with h2t|h2t
  · rw [hF.right t h2t] at h3
    nlinarith
  · have h4 := h.linear ht0.le h2t.le
    have h5 : (A-M)*(2-x) ≤ (1-0.4*t)*(2-x) := mul_le_mul_of_nonneg_right (by linarith) h2.le
    nlinarith [mul_nonneg ht0.le (by linarith : 0 ≤ 4/7-x)]

/-- The excess (R - r₀)₊ for one column. -/
def mixExcess (c : MixColumn) (x y : ℝ) : ℝ :=
  max 0 (pairingR (tableProfile c.table) 1 1 x y - c.floor/100000)

theorem mixExcess_nonneg (c : MixColumn) (x y : ℝ) : 0 ≤ mixExcess c x y := le_max_left _ _

theorem mixExcess_zero {c : MixColumn} {x y : ℝ}
    (h : pairingR (tableProfile c.table) 1 1 x y ≤ c.floor/100000) : mixExcess c x y = 0 :=
  max_eq_left (by linarith)

/-- Terms with 3x+y ≤ 2 are zero. -/
theorem mixExcess_low {c : MixColumn} (h : MixTable c.table) {x y : ℝ} (hx : 0 < x)
    (hs : 3*x+y ≤ 2) : mixExcess c x y = 0 := by
  refine mixExcess_zero ?_
  rw [pairingR_eq_sum h.profile hx (M := 0) (by norm_num; linarith), range_zero, sum_empty,
    zero_div]
  positivity

/-! ### Reduction to coprime pairs -/

/-- A sum is bounded by another along a map that is injective on the index set. -/
theorem mix_sum_le {ι κ : Type*} {S : Finset ι} {T : Finset κ} (e : ι → κ) {f : ι → ℝ} {k : κ → ℝ}
    (hk : ∀ t ∈ T, 0 ≤ k t) (he : ∀ i ∈ S, f i ≠ 0 → e i ∈ T ∧ f i ≤ k (e i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, f i ≠ 0 → f j ≠ 0 → e i = e j → i = j) :
    ∑ i ∈ S, f i ≤ ∑ t ∈ T, k t := by
  classical
  calc ∑ i ∈ S, f i = ∑ i ∈ S with f i ≠ 0, f i := (sum_filter_ne_zero S).symm
    _ ≤ ∑ i ∈ S with f i ≠ 0, k (e i) := sum_le_sum fun i hi =>
        (he i (mem_filter.mp hi).1 (mem_filter.mp hi).2).2
    _ = ∑ t ∈ {i ∈ S | f i ≠ 0}.image e, k t := (sum_image fun i hi j hj =>
        hinj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2
          (mem_filter.mp hj).2).symm
    _ ≤ ∑ t ∈ T, k t := by
        refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t ht _ => hk t ht
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
        exact (he i (mem_filter.mp hi).1 (mem_filter.mp hi).2).1

/-- The coprime pairs (a,b) with a/N ≤ 4/(3g) < b/N < 2. Here a belongs to the partner. -/
def mixPairs (N : ℝ) (g : ℕ) : Finset (ℕ × ℕ) :=
  (range ⌈2*N⌉₊ ×ˢ range ⌈2*N⌉₊).filter fun p =>
    0 < p.1 ∧ p.1.Coprime p.2 ∧ (p.1:ℝ)*(3*g) ≤ 4*N ∧ 4*N < p.2*(3*g) ∧ (p.2:ℝ) < 2*N

theorem mem_mixPairs {g : ℕ} {p : ℕ × ℕ} : p ∈ mixPairs N g ↔
    0 < p.1 ∧ p.1.Coprime p.2 ∧ (p.1:ℝ)*(3*g) ≤ 4*N ∧ 4*N < p.2*(3*g) ∧ (p.2:ℝ) < 2*N := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  obtain ⟨_,_,h₁,h₂,h₃⟩ := h
  have hg : (0:ℝ) ≤ 3*g := by positivity
  have : (p.1:ℝ) < p.2 := lt_of_mul_lt_mul_right (h₁.trans_lt h₂) hg
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (this.trans h₃)),
    mem_range.mpr (Nat.lt_ceil.mpr h₃)⟩

/-- The coprime sum of the excess over all the mixed rectangles of a column. -/
def mixCoprime (c : MixColumn) (N : ℝ) : ℝ :=
  ∑ g ∈ range c.rects, ∑ p ∈ mixPairs N (g+1), mixExcess c (p.1/N) (p.2/N)

/-- The map (u,w) ↦ (g-1,(w/g,u/g)) is injective, and all summands are nonnegative. -/
theorem mixed_reduce {c : MixColumn} {U L : Finset ℕ} (hN : 0 < N)
    (hU : ∀ u ∈ U, 4*N/3 < (u:ℝ)) (hL : ∀ w ∈ L, 0 < w ∧ (w:ℝ) ≤ 4*N/3)
    (h0 : ∀ u ∈ U, ∀ w ∈ L, mixExcess c (pairingX N u w) (pairingY N u w) ≠ 0 →
      pairingY N u w < 2 ∧ u.gcd w ≤ c.rects) :
    ∑ u ∈ U, ∑ w ∈ L, mixExcess c (pairingX N u w) (pairingY N u w) ≤ mixCoprime c N := by
  rw [← sum_product', mixCoprime, sum_sigma']
  refine mix_sum_le (fun p => ⟨p.1.gcd p.2 - 1, p.2/p.1.gcd p.2, p.1/p.1.gcd p.2⟩)
    (fun _ _ => mixExcess_nonneg _ _ _) ?_ ?_
  · rintro ⟨u,w⟩ hp hne
    obtain ⟨hu,hw⟩ := mem_product.mp hp
    obtain ⟨hy,hg⟩ := h0 u hu w hw hne
    have hw0 := (hL w hw).1
    have hgp : 0 < u.gcd w := Nat.gcd_pos_of_pos_right u hw0
    have hg' : (0:ℝ) < u.gcd w := by exact_mod_cast hgp
    have e₁ : ((w/u.gcd w : ℕ):ℝ) = w/u.gcd w := Nat.cast_div (Nat.gcd_dvd_right u w) hg'.ne'
    have e₂ : ((u/u.gcd w : ℕ):ℝ) = u/u.gcd w := Nat.cast_div (Nat.gcd_dvd_left u w) hg'.ne'
    dsimp only
    refine ⟨mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), mem_mixPairs.mpr ?_⟩, ?_⟩
    · dsimp only
      rw [Nat.sub_add_cancel hgp, e₁, e₂]
      refine ⟨Nat.div_pos (Nat.le_of_dvd hw0 (Nat.gcd_dvd_right u w)) hgp, ?_, ?_, ?_, ?_⟩
      · exact (Nat.coprime_div_gcd_div_gcd hgp).symm
      · have := (hL w hw).2
        rw [show (w:ℝ)/u.gcd w*(3*u.gcd w) = 3*w by field_simp]
        linarith
      · have := hU u hu
        rw [show (u:ℝ)/u.gcd w*(3*u.gcd w) = 3*u by field_simp]
        linarith
      · rw [pairingY, div_lt_iff₀ (by positivity)] at hy
        rw [div_lt_iff₀ hg']
        linarith
    · rw [e₁, e₂, div_div, div_div, mul_comm (u.gcd w : ℝ)]
      exact le_rfl
  · rintro ⟨u,w⟩ hp ⟨u',w'⟩ hp' _ _ h
    have hw := (hL w (mem_product.mp hp).2).1
    have hw' := (hL w' (mem_product.mp hp').2).1
    have hg := Nat.gcd_pos_of_pos_right u hw
    have hg' := Nat.gcd_pos_of_pos_right u' hw'
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨h₁,h₂,h₃⟩ := h
    have hgg : u.gcd w = u'.gcd w' := by omega
    have e₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left u w)
    have e₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right u w)
    rw [h₃, hgg, Nat.div_mul_cancel (Nat.gcd_dvd_left u' w')] at e₁
    rw [h₂, hgg, Nat.div_mul_cancel (Nat.gcd_dvd_right u' w')] at e₂
    rw [e₁, e₂]

/-- For g beyond the mixed rectangles of a column the excess vanishes, if 1/(2-4/(3g)) ≤ r₀. -/
theorem mixExcess_large_gcd {c : MixColumn} (h : MixTable c.table) (hN : 0 < N)
    (hc : 3 ≤ c.rects) (hr : 1/(2-4/(3*((c.rects:ℝ)+1))) ≤ c.floor/100000) {u w : ℕ} (hu : 0 < u)
    (hw : 0 < w) (hwL : (w:ℝ) ≤ 4*N/3) (hy : pairingY N u w < 2) (hg : c.rects < u.gcd w) :
    mixExcess c (pairingX N u w) (pairingY N u w) = 0 := by
  obtain ⟨hx0,hy0⟩ := pairing_xy_pos hN hu hw
  have hc' : (3:ℝ) ≤ c.rects := by exact_mod_cast hc
  have hg' : (c.rects:ℝ)+1 ≤ u.gcd w := by exact_mod_cast hg
  have hx : pairingX N u w ≤ 4/(3*((c.rects:ℝ)+1)) := by
    rw [pairingX, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (w:ℝ)*(3*((c.rects:ℝ)+1)) ≤ 4*N/3*(3*(u.gcd w)) := by gcongr
      _ = _ := by ring
  have hx1 : 4/(3*((c.rects:ℝ)+1)) ≤ 1/3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine mixExcess_zero ((h.small_row hx0 (by linarith) hy0 hy.le).trans (le_trans ?_ hr))
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem mixColumns_rects : ∀ c ∈ mixColumns,
    3 ≤ c.rects ∧ c.rects ≤ 7 ∧ 1/(2-4/(3*((c.rects:ℝ)+1))) ≤ c.floor/100000 := by
  intro c hc
  simp only [mixColumns, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl <;> norm_num

/-- The sum in (20b) is at most the coprime sum, once R ≤ r₀ for y ≥ 2. -/
theorem mixed_le_coprime {c : MixColumn} (hc : c ∈ mixColumns) {U L : Finset ℕ} (hN : 0 < N)
    (hy : ∀ x y, 0 < x → x ≤ 4/3 → 2 ≤ y →
      pairingR (tableProfile c.table) 1 1 x y ≤ c.floor/100000)
    (hU : ∀ u ∈ U, 4*N/3 < (u:ℝ)) (hL : ∀ w ∈ L, 0 < w ∧ (w:ℝ) ≤ 4*N/3) :
    ∑ u ∈ U, ∑ w ∈ L, mixExcess c (pairingX N u w) (pairingY N u w) ≤ mixCoprime c N := by
  obtain ⟨h3,_,hr⟩ := mixColumns_rects c hc
  refine mixed_reduce hN hU hL fun u hu w hw hne => ?_
  obtain ⟨hw0,hwL⟩ := hL w hw
  have hu0 : 0 < u := by
    have : (0:ℝ) < u := lt_trans (by positivity) (hU u hu)
    exact_mod_cast this
  have hy2 : pairingY N u w < 2 := by
    by_contra! hy2
    refine hne (mixExcess_zero (hy _ _ (pairing_xy_pos hN hu0 hw0).1 ?_ hy2))
    have hg : (1:ℝ) ≤ u.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_right u hw0
    rw [pairingX, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨hy2, ?_⟩
  by_contra! hg
  exact hne (mixExcess_large_gcd (mixColumns_tables c hc) hN h3 hr hu0 hw0 hwL hy2 hg)

/-! ### The finite sizes -/

theorem mixSum_eq (f : ℕ → ℕ) (n : ℕ) : mixSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mixSum, ih, sum_range_succ]

/-- The integer excess bounds the excess of a coprime pair. -/
theorem mixEntry_bound {c : MixColumn} (h : MixTable c.table) {q x y : ℕ} (hq : 0 < q) (hx : 0 < x)
    (hy : 0 < y) (hxq : 211*x ≤ 2*q) (hs : 3*(211*x)+211*y ≤ 6*q) (hco : x.Coprime y) :
    mixExcess c ((211*x:ℕ)/q) ((211*y:ℕ)/q) ≤ mixEntry c q x y/100000 := by
  have hb := mixRow_bound h (by omega : 0 < 211*x) (by omega : 0 < 211*y) hq hxq hs
  rw [mixEntry, ite_eq_left (by rw [hco.gcd_eq_one, Nat.gcd_one_left])]
  refine max_le (by positivity) ?_
  have : (mixRow c.table (211*x) (211*y) q : ℝ) - c.floor ≤
      ((mixRow c.table (211*x) (211*y) q - c.floor : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast le_tsub_add
  refine (sub_le_sub_right hb _).trans ?_
  rw [← sub_div]
  gcongr

/-- The function *finite* bounds the coprime sum for N = 200m/211. -/
theorem mixFinite_bound {c : MixColumn} (h : MixTable c.table) {m : ℕ} (hm : 0 < m) :
    mixCoprime c ((200*m:ℕ)/211) ≤ mixFinite c m/100000 := by
  obtain ⟨q,hq⟩ : ∃ q, q = 200*m := ⟨_,rfl⟩
  have hq0 : 0 < q := by omega
  have hq' : (0:ℝ) < q := by exact_mod_cast hq0
  rw [mixFinite, ← hq]
  simp only [mixSum_eq]
  push_cast
  rw [mixCoprime, sum_div]
  refine sum_le_sum fun g _ => ?_
  set k := 4*q/(633*(g+1)) with hk
  rw [sum_div]
  simp only [sum_div]
  have key : ∀ p ∈ mixPairs ((q:ℝ)/211) (g+1), mixExcess c (p.1/(q/211)) (p.2/(q/211)) ≠ 0 →
      0 < p.1 ∧ p.1.Coprime p.2 ∧ p.1 ≤ k ∧ 633*p.1 ≤ 4*q ∧ 211*p.2 < 2*q ∧
        max (k+1) (2*q/211-3*p.1) ≤ p.2 := by
    rintro ⟨x,y⟩ hp hne
    obtain ⟨hx0,hco,h₁,h₂,h₃⟩ := mem_mixPairs.mp hp
    dsimp only at hx0 hco h₁ h₂ h₃ hne ⊢
    rw [← mul_div_assoc] at h₁ h₂ h₃
    rw [le_div_iff₀ (by norm_num)] at h₁
    rw [div_lt_iff₀ (by norm_num)] at h₂
    rw [lt_div_iff₀ (by norm_num)] at h₃
    have h₁' : x*(633*(g+1)) ≤ 4*q := by
      have : (x:ℝ)*(633*(g+1)) ≤ 4*q := by push_cast at h₁; linarith
      exact_mod_cast this
    have h₂' : 4*q < y*(633*(g+1)) := by
      have : (4:ℝ)*q < y*(633*(g+1)) := by push_cast at h₂; linarith
      exact_mod_cast this
    have h₃' : 211*y < 2*q := by
      have : (211:ℝ)*y < 2*q := by linarith
      exact_mod_cast this
    have hxk : x ≤ k := (Nat.le_div_iff_mul_le (by positivity)).mpr h₁'
    have hyk : k < y := (Nat.div_lt_iff_lt_mul (by positivity)).mpr h₂'
    have h₅ : 2*q < 211*(3*x+y) := by
      by_contra! h₅
      refine hne (mixExcess_low h (by positivity) ?_)
      have : (211:ℝ)*(3*x+y) ≤ 2*q := by exact_mod_cast h₅
      rw [div_div_eq_mul_div, div_div_eq_mul_div, ← mul_div_assoc, ← add_div, div_le_iff₀ hq']
      linarith
    exact ⟨hx0, hco, hxk, by nlinarith, h₃', by omega⟩
  rw [sum_sigma']
  refine mix_sum_le (fun p => ⟨p.1-1, p.2 - max (k+1) (2*q/211-3*p.1)⟩)
    (fun _ _ => by positivity) ?_ ?_
  · rintro ⟨x,y⟩ hp hne
    obtain ⟨hx0,hco,hxk,h₄,h₃,h₆⟩ := key _ hp hne
    dsimp only at hx0 hco hxk h₄ h₃ h₆ ⊢
    refine ⟨mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), mem_range.mpr ?_⟩, ?_⟩
    · dsimp only
      rw [Nat.sub_add_cancel hx0]
      omega
    · rw [Nat.sub_add_cancel hx0, Nat.add_sub_cancel' h₆]
      have := mixEntry_bound h hq0 hx0 (by omega) (by omega) (by omega) hco
      refine le_trans (le_of_eq ?_) this
      push_cast
      congr 1 <;> field_simp
  · rintro ⟨x,y⟩ hp ⟨x',y'⟩ hp' hne hne' he
    obtain ⟨hx0,_,_,_,_,h₆⟩ := key _ hp hne
    obtain ⟨hx0',_,_,_,_,h₆'⟩ := key _ hp' hne'
    simp only [Sigma.mk.injEq, heq_eq_eq] at he
    dsimp only at hx0 hx0' h₆ h₆'
    obtain ⟨e₁,e₂⟩ := he
    obtain rfl : x = x' := by omega
    obtain rfl : y = y' := by omega
    rfl

end LonelyRunner.Gain55
