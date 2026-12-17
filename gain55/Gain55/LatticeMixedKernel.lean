module

public import Gain55.LatticeMixedDefs
public import Gain55.TableTests

@[expose] public section

/-!
Soundness of the integer kernels of §10, part "Bounding the kernels on rectangles". The exact row
is `mixRow`, the bound on a rectangle is `mixCell`.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

variable {a : List ℕ}

/-- The properties of the two tables used for mixed pairs. The last one is F(t) ≥ 0.4t at knots. -/
def MixTable (a : List ℕ) : Prop :=
  TableValid a ∧ a.getD (tablePieces a) 0 = 1000000 ∧ 2 ∣ tablePieces a ∧
    ∀ i ≤ tablePieces a, 800000*i ≤ tablePieces a * a.getD i 0

instance (a : List ℕ) : Decidable (MixTable a) := by unfold MixTable; infer_instance

theorem mixColumns_tables : ∀ c ∈ mixColumns, MixTable c.table := by decide +kernel

/-! ### Values of a table -/

/-- Linear interpolation on piece i. -/
theorem tableProfile_piece (h : TableValid a) {i : ℕ} (hi : i < tablePieces a) {t : ℝ}
    (h₁ : (i:ℝ) ≤ tablePieces a*t/2) (h₂ : tablePieces a*t/2 ≤ i+1) :
    tableProfile a t =
      ((a.getD i 0 : ℝ) + ((a.getD (i+1) 0 : ℝ) - a.getD i 0)*(tablePieces a*t/2 - i))/1000000 := by
  rw [tableProfile, ← sum_subset (range_subset_range.mpr (Nat.succ_le_of_lt hi)), sum_range_succ,
    sum_congr rfl (g := tableStep a), tableStep_sum h.2.1, min_eq_right (by linarith),
    max_eq_right (by linarith), tableStep]
  · ring
  · intro j hj
    have : (j:ℝ) + 1 ≤ i := by exact_mod_cast mem_range.mp hj
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · intro j _ hj
    have : (i:ℝ) + 1 ≤ j := by exact_mod_cast not_lt.mp (mem_range.not.mp hj)
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem MixTable.profile (h : MixTable a) : PairingProfile (tableProfile a) 1 := by
  have := tableProfile_pairing h.1
  rwa [tableMass, h.2.1, show ((1000000:ℕ):ℝ)/1000000 = 1 by norm_num] at this

private theorem exists_piece {k : ℕ} {u : ℝ} (h0 : 0 ≤ u) (h1 : u < k) :
    ∃ i < k, (i:ℝ) ≤ u ∧ u ≤ i+1 :=
  ⟨⌊u⌋₊, (Nat.floor_lt h0).mpr h1, Nat.floor_le h0, (Nat.lt_floor_add_one u).le⟩

/-- F(t) ≥ 0.4t on [0,2], from the knot values. -/
theorem MixTable.linear (h : MixTable a) {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    0.4*t ≤ tableProfile a t := by
  have hk : (0:ℝ) < tablePieces a := by exact_mod_cast h.1.1
  rcases h2.eq_or_lt with rfl|h2
  · rw [h.profile.right 2 le_rfl]; norm_num
  obtain ⟨i,hi,h₁,h₂⟩ := exists_piece (k := tablePieces a) (u := tablePieces a*t/2)
    (by positivity) (by nlinarith)
  rw [tableProfile_piece h.1 hi h₁ h₂]
  have e₁ : (800000:ℝ)*i ≤ tablePieces a * a.getD i 0 := by exact_mod_cast h.2.2.2 i hi.le
  have e₂ : (800000:ℝ)*(i+1) ≤ tablePieces a * a.getD (i+1) 0 := by
    exact_mod_cast h.2.2.2 (i+1) hi
  set s := (tablePieces a:ℝ)*t/2 - i with hs
  have ht : tablePieces a*t = 2*(i+s) := by rw [hs]; ring
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 0 ≤ 1-s := by linarith
  refine le_of_mul_le_mul_left ?_ hk
  nlinarith [mul_le_mul_of_nonneg_left e₁ hs1, mul_le_mul_of_nonneg_left e₂ hs0]

/-- The integer mixVal is the exact value 1e6 x F(v/x). -/
theorem mixVal_eq (h : MixTable a) {x : ℕ} (hx : 0 < x) (v : ℕ) :
    (mixVal a x v : ℝ) = 1000000*x*tableProfile a (v/x) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  unfold mixVal
  split_ifs with h2
  · have : (2:ℝ) ≤ v/x := by rw [le_div_iff₀ hx']; exact_mod_cast h2
    rw [h.profile.right _ this]
    push_cast; ring
  · obtain ⟨m,hm⟩ := h.2.2.1
    have hm' : tablePieces a/2 = m := by omega
    rw [hm']
    set j := v*m/x with hj
    have hm0 : 0 < m := by have := h.1.1; omega
    have hjm : j < tablePieces a := by
      rw [hj, Nat.div_lt_iff_lt_mul hx, hm]
      nlinarith
    have hjle : j*x ≤ v*m := Nat.div_mul_le_self _ _
    have hjlt : v*m < (j+1)*x := by
      have := Nat.lt_div_mul_add (a := v*m) hx
      rw [add_mul, one_mul]; exact this
    have e : (tablePieces a:ℝ)*(v/x)/2 = v*m/x := by rw [hm]; push_cast; ring
    have h₁ : (j:ℝ) ≤ tablePieces a*(v/x)/2 := by
      rw [e, le_div_iff₀ hx']; exact_mod_cast hjle
    have h₂ : tablePieces a*((v:ℝ)/x)/2 ≤ j+1 := by
      rw [e, div_le_iff₀ hx']; exact_mod_cast hjlt.le
    rw [tableProfile_piece h.1 hjm h₁ h₂, e]
    push_cast [Nat.cast_sub hjle, Nat.cast_sub (h.1.2.2.2 j hjm)]
    field_simp

theorem mixVal_le (h : MixTable a) {x : ℕ} (hx : 0 < x) (v : ℕ) : mixVal a x v ≤ 1000000*x := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have : (mixVal a x v : ℝ) ≤ (1000000*x : ℕ) := by
    rw [mixVal_eq h hx]
    push_cast
    exact mul_le_of_le_one_right (by positivity) (h.profile.range _).2
  exact_mod_cast this

/-! ### The exact row -/

private theorem cast_tsub (m n : ℕ) : ((m-n : ℕ):ℝ) = max 0 ((m:ℝ)-n) := by
  rcases le_total m n with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]

theorem mixUp_ge (n : ℕ) {d : ℕ} (hd : 0 < d) : (n:ℝ)/d ≤ mixUp n d := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have : n ≤ mixUp n d*d := by
    have := Nat.lt_div_mul_add (a := n+d-1) hd
    unfold mixUp
    omega
  exact_mod_cast this

theorem mixUp_le {n d m : ℕ} (hd : 0 < d) (h : n ≤ m*d) : mixUp n d ≤ m := by
  rw [mixUp, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

/-- The subtracted maximum is F(b/x) + (-b/x)₊. -/
private theorem max_split {F : ℝ → ℝ} (hF : PairingProfile F 1) (t : ℝ) :
    max (F t) (-t) = F t + max 0 (-t) := by
  rcases le_total t 0 with h|h
  · rw [hF.left t h, zero_add]
  · rw [max_eq_left (by linarith : -t ≤ 0), add_zero, max_eq_left]
    linarith [(hF.range t).1]

private theorem mixTerm_eq (h : MixTable a) {x y q d : ℕ} (hx : 0 < x) (hq : 0 < q)
    (hd : x ≤ d+y) : (mixTerm a x y d : ℝ) =
      1000000*q*pairingH (tableProfile a) 1 1 (x/q) (y/q) (d/q) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have e₁ : ((d:ℝ)/q + y/q - x/q)/(x/q) = (d+y-x)/x := by field_simp
  have e₂ : ((d:ℝ)/q - y/q - x/q)/(x/q) = (d-y-x)/x := by field_simp
  have e₃ : (1:ℝ)*(x/q + y/q - d/q)/(1*(x/q)) = -((d-y-x)/x) := by field_simp; ring
  have e₄ : tableProfile a (max 0 ((d:ℝ)-(x+y))/x) = tableProfile a ((d-y-x)/x) := by
    rcases le_total ((d:ℝ)-(x+y)) 0 with hb|hb
    · rw [max_eq_left hb, zero_div, h.profile.left 0 le_rfl, h.profile.left]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hx'.le
    · rw [max_eq_right hb, ← sub_sub, sub_right_comm]
  have e₅ : max 0 ((x:ℝ)+y-d) = x*max 0 (-(((d:ℝ)-y-x)/x)) := by
    rw [mul_max_of_nonneg _ _ hx'.le, mul_zero]
    congr 1
    field_simp
    ring
  rw [pairingH, e₁, e₂, e₃, max_split h.profile, mixTerm, cast_tsub]
  push_cast
  rw [mixVal_eq h hx, mixVal_eq h hx, cast_tsub (x+y) d, cast_tsub d (x+y), Nat.cast_sub hd]
  push_cast
  rw [e₅, e₄]
  generalize tableProfile a (((d:ℝ)+y-x)/x) = A
  generalize tableProfile a (((d:ℝ)-y-x)/x) = B
  generalize max 0 (-(((d:ℝ)-y-x)/x)) = C
  rw [show (1000000:ℝ)*x*A - (1000000*x*B + 1000000*(x*C)) = 1000000*x*(A-(B+C)) by ring,
    ← mul_assoc, show (1000000:ℝ)*q*(x/q) = 1000000*x by field_simp,
    mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 1000000*x), mul_zero]

/-- In a mixed rectangle only j = 1 and j = 2 contribute. -/
theorem mixed_two_terms {F : ℝ → ℝ} (hF : PairingProfile F 1) {x y : ℝ} (hx : 0 < x)
    (h : 3*x+y ≤ 6) : pairingR F 1 1 x y = (pairingH F 1 1 x y 2 + pairingH F 1 1 x y 4)/(x*y) := by
  rw [pairingR_eq_sum hF hx (M := 2) (by norm_num; linarith), sum_range_succ, sum_range_one]
  norm_num

/-- The exact row is at most mixRow/1e5. -/
theorem mixRow_bound (h : MixTable a) {x y q : ℕ} (hx : 0 < x) (hy : 0 < y) (hq : 0 < q)
    (hxq : x ≤ 2*q) (hs : 3*x+y ≤ 6*q) :
    pairingR (tableProfile a) 1 1 (x/q) (y/q) ≤ mixRow a x y q/100000 := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hs' : 3*(x:ℝ)+y ≤ 6*q := by exact_mod_cast hs
  rw [mixed_two_terms h.profile (by positivity) (by
    rw [← mul_div_assoc, ← add_div, div_le_iff₀ hq']; exact hs'), le_div_iff₀ (by norm_num)]
  refine le_trans (le_of_eq ?_) (mixUp_ge _ (by positivity))
  push_cast
  rw [mixTerm_eq h hx hq (by omega), mixTerm_eq h hx hq (by omega)]
  push_cast
  rw [show 2*(q:ℝ)/q = 2 by field_simp, show 4*(q:ℝ)/q = 4 by field_simp]
  field_simp
  ring

/-! ### The bound on a rectangle -/

/-- The largest value of the positive part on a rectangle. -/
private theorem height_le {F : ℝ → ℝ} (hF : PairingProfile F 1) {ξ η x X y Y d : ℝ} (h0 : 0 < ξ)
    (hx : x ≤ ξ) (hX : ξ ≤ X) (hη : 0 ≤ η) (hy : y ≤ η) (hY : η ≤ Y) (hYd : Y ≤ d) {T S L : ℝ}
    (hT : 0 < x ∧ F ((d+Y-x)/x) ≤ T ∨ 1 ≤ T) (hS : S ≤ F ((d-Y-X)/X))
    (hL : L ≤ 0 ∨ 0 < x ∧ L ≤ (x+y-d)/x) :
    max 0 (F ((d+η-ξ)/ξ) - max (F ((d-η-ξ)/ξ)) (1*(ξ+η-d)/(1*ξ))) ≤ max 0 (T - max S L) := by
  refine max_le_max le_rfl (sub_le_sub ?_ (max_le ?_ ?_))
  · rcases hT with ⟨hx0,hT⟩|hT
    · refine (hF.mono ?_).trans hT
      rw [sub_div, sub_div, div_self h0.ne', div_self hx0.ne']
      gcongr
      linarith
    · exact (hF.range _).2.trans hT
  · refine le_max_of_le_left (hS.trans (hF.mono ?_))
    have hX0 := h0.trans_le hX
    rw [sub_div _ X, sub_div _ ξ, div_self h0.ne', div_self hX0.ne']
    gcongr
    linarith
  · rcases hL with hL|⟨hx0,hL⟩
    · exact le_max_of_le_left (hL.trans (hF.range _).1)
    · refine le_max_of_le_right (hL.trans ?_)
      rw [one_mul, one_mul, show (x+y-d)/x = 1 - (d-y)/x by field_simp; ring,
        show (ξ+η-d)/ξ = 1 - (d-η)/ξ by field_simp; ring]
      gcongr
      linarith

private theorem floor_le (n : ℕ) {d : ℕ} : ((n/d : ℕ):ℝ) ≤ n/d := Nat.cast_div_le

private theorem cellTerm_ge (h : MixTable a) {x X y Y d Q : ℕ} (hQ : 0 < Q) (hX0 : 0 < X)
    (hxd : x ≤ d+Y) (hYd : Y ≤ d) {ξ η : ℝ} (h0 : 0 < ξ) (hx : (x:ℝ)/Q ≤ ξ) (hX : ξ ≤ X/Q)
    (hy : (y:ℝ)/Q ≤ η) (hY : η ≤ Y/Q) :
    pairingH (tableProfile a) 1 1 ξ η (d/Q) ≤ ξ*(mixCellTerm a x X y Y d/100000) := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hX' : (0:ℝ) < X := by exact_mod_cast hX0
  have hη : 0 ≤ η := le_trans (by positivity) hy
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  refine (height_le h.profile h0 hx hX hη hy hY (d := d/Q) (by gcongr)
    (T := (if x = 0 then 100000 else mixUp (mixVal a x (d+Y-x)) (10*x) : ℕ)/100000)
    (S := (mixVal a X (d-(X+Y))/(10*X) : ℕ)/100000) (L := ((x+y-d)*100000/x : ℕ)/100000)
    ?_ ?_ ?_).trans (le_of_eq ?_)
  · split_ifs with hx0
    · exact Or.inr (by norm_num)
    · have hx1 : 0 < x := Nat.pos_of_ne_zero hx0
      have hx1' : (0:ℝ) < x := by exact_mod_cast hx1
      refine Or.inl ⟨by positivity, ?_⟩
      rw [le_div_iff₀ (by norm_num)]
      refine le_trans (le_of_eq ?_) (mixUp_ge _ (by positivity))
      rw [mixVal_eq h hx1, Nat.cast_sub hxd,
        show ((d:ℝ)/Q + Y/Q - x/Q)/(x/Q) = (d+Y-x)/x by field_simp]
      push_cast
      field_simp
      ring
  · rw [div_le_iff₀ (by norm_num)]
    refine (floor_le _).trans (le_of_eq ?_)
    have e : tableProfile a ((d-(X+Y) : ℕ)/X) = tableProfile a (((d:ℝ)/Q - Y/Q - X/Q)/(X/Q)) := by
      rw [show ((d:ℝ)/Q - Y/Q - X/Q)/(X/Q) = (d-Y-X)/X by field_simp, cast_tsub]
      push_cast
      rcases le_total ((d:ℝ)-(X+Y)) 0 with hb|hb
      · rw [max_eq_left hb, zero_div, h.profile.left 0 le_rfl, h.profile.left]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hX'.le
      · rw [max_eq_right hb, ← sub_sub, sub_right_comm]
    rw [mixVal_eq h hX0, e]
    push_cast
    field_simp
    ring
  · rcases le_or_gt (x+y) d with hb|hb
    · left
      rw [Nat.sub_eq_zero_of_le hb]
      simp
    · have hx1 : 0 < x := by
        by_contra! hx0
        have hy' : (y:ℝ) ≤ Y := by
          have := hy.trans hY
          rwa [div_le_div_iff_of_pos_right hQ'] at this
        have : y ≤ Y := by exact_mod_cast hy'
        omega
      have hx1' : (0:ℝ) < x := by exact_mod_cast hx1
      right
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by norm_num)]
      refine (floor_le _).trans (le_of_eq ?_)
      push_cast [Nat.cast_sub hb.le]
      field_simp
  · rw [mixCellTerm, cast_tsub, ← max_div_div_right (by norm_num), zero_div, sub_div]
    push_cast
    rw [max_div_div_right (by norm_num)]

/-- The function *row* of grids.cpp bounds R on the whole rectangle. -/
theorem mixCell_bound (h : MixTable a) {x X y Y Q : ℕ} (hQ : 0 < Q) (hX0 : 0 < X) (hy0 : 0 < y)
    (hx2 : x ≤ 2*Q) (hY2 : Y ≤ 2*Q) {ξ η : ℝ} (h0 : 0 < ξ) (hx : (x:ℝ)/Q ≤ ξ) (hX : ξ ≤ X/Q)
    (hy : (y:ℝ)/Q ≤ η) (hY : η ≤ Y/Q) (hs : 3*ξ+η ≤ 6) :
    pairingR (tableProfile a) 1 1 ξ η ≤ mixCell a Q x X y Y/100000 := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hy' : (0:ℝ) < y := by exact_mod_cast hy0
  have hη : 0 < η := (by positivity : (0:ℝ) < y/Q).trans_le hy
  have h₂ := cellTerm_ge h (d := 2*Q) hQ hX0 (by omega) hY2 h0 hx hX hy hY
  have h₄ := cellTerm_ge h (d := 4*Q) hQ hX0 (by omega) (by omega) h0 hx hX hy hY
  push_cast at h₂ h₄
  rw [show 2*(Q:ℝ)/Q = 2 by field_simp] at h₂
  rw [show 4*(Q:ℝ)/Q = 4 by field_simp] at h₄
  rw [mixed_two_terms h.profile h0 hs, div_le_iff₀ (by positivity)]
  refine (add_le_add h₂ h₄).trans ?_
  have hM0 : (0:ℝ) ≤ mixCell a Q x X y Y := Nat.cast_nonneg _
  have hu := mixUp_ge ((mixCellTerm a x X y Y (2*Q) + mixCellTerm a x X y Y (4*Q))*Q) hy0
  rw [← mixCell, div_le_iff₀ hy'] at hu
  push_cast at hu
  generalize ((mixCell a Q x X y Y : ℕ) : ℝ) = M at hu hM0 ⊢
  set s : ℝ := (mixCellTerm a x X y Y (2*Q) : ℝ) + mixCellTerm a x X y Y (4*Q) with hs'
  have h₅ : s ≤ M*η := by
    rw [div_le_iff₀ hQ'] at hy
    refine le_of_mul_le_mul_right (hu.trans ?_) hQ'
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hy hM0
  calc ξ*(mixCellTerm a x X y Y (2*Q)/100000) + ξ*(mixCellTerm a x X y Y (4*Q)/100000)
      = ξ*s/100000 := by rw [hs']; ring
    _ ≤ ξ*(M*η)/100000 := by gcongr
    _ = _ := by ring

end LonelyRunner.Gain55
