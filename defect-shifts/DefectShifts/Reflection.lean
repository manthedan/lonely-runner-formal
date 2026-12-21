module
public import DefectShifts.Basic
public import Mathlib.Data.ZMod.Units

@[expose] public section
noncomputable section
namespace DefectShifts

theorem liftNum (a : ℚ) (v : ℕ) (hv : 0 < v) :
    ∃ n j : ℤ, n = a.num + a.den*j ∧ IsCoprime ((a.den*v:ℕ):ℤ) n := by
  have : NeZero (a.den*v) := ⟨Nat.mul_ne_zero a.den_ne_zero hv.ne'⟩
  have H : IsCoprime a.num (a.den:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using a.reduced
  obtain ⟨w, hw⟩ := ZMod.unitsMap_surjective (dvd_mul_right a.den v) (ZMod.unitOfIsCoprime a.num H)
  rw [ZMod.unitsMap_def, ← Units.val_inj, Units.coe_map, MonoidHom.coe_ofClass,
    ZMod.coe_unitOfIsCoprime] at hw
  let n : ℤ := w.val.val
  have hn : (n : ZMod (a.den*v)) = w.val := by simp [n]
  have he : (a.num : ZMod a.den) = n := by
    rw [← hw, ← hn, map_intCast]
  obtain ⟨j,hj⟩ := Int.modEq_iff_add_fac.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp he)
  exact ⟨n,j,hj,(ZMod.isUnit_intCast_iff_isCoprime _ _).mp (hn.symm ▸ w.isUnit)⟩

theorem freeZero (v : ℕ) (hv : 0 < v) (a : ℝ) (h : ¬ ∃ i : ℤ, 2*a = i) :
    ∃ p : ℝ, (∃ j : ℤ, v*p-a = j) ∧
      ∀ u : ℕ, 0 < u → u < v → ¬ ∃ i : ℤ, 2*u*p = i := by
  have V : (0:ℝ) < v := by exact_mod_cast hv
  by_cases rat : ∃ b : ℚ, (b:ℝ) = a
  · obtain ⟨b,rfl⟩ := rat
    obtain ⟨n,j,e,c⟩ := liftNum b v hv
    have D : (0:ℝ) < b.den := by exact_mod_cast b.den_pos
    have B : 2 < b.den := by
      by_contra! s
      have := b.den_pos
      rcases (show b.den = 1 ∨ b.den = 2 by omega) with f|f
      · exact h ⟨2*b.num, by rw [Rat.cast_def,f]; push_cast; ring⟩
      · exact h ⟨b.num, by rw [Rat.cast_def,f]; push_cast; ring⟩
    refine ⟨n/((b.den:ℝ)*v),⟨j,?_⟩,?_⟩
    · rw [Rat.cast_def,e]; push_cast; field_simp; ring
    · rintro u hu lt ⟨i,hi⟩
      have E : (n:ℝ)*(2*u) = (b.den:ℝ)*v*i := by field_simp at hi; nlinarith
      have dv : ((b.den*v:ℕ):ℤ) ∣ 2*(u:ℤ) :=
        c.dvd_of_dvd_mul_left ⟨i, by exact_mod_cast E⟩
      have g := Int.le_of_dvd (show (0:ℤ) < 2*u by omega) dv
      have f := Nat.mul_le_mul_right v B.le
      push_cast at g
      have T : (2:ℤ)*v ≤ (b.den:ℤ)*v := by exact_mod_cast f
      omega
  · refine ⟨a/v,⟨0,by field_simp; simp⟩,?_⟩
    rintro u hu _ ⟨i,hi⟩
    have U : (0:ℝ) < u := by exact_mod_cast hu
    apply rat
    refine ⟨i*v/(2*u),?_⟩
    push_cast
    field_simp at hi ⊢
    nlinarith

theorem localBound (x c u : ℝ) (hc : 0 < c) (hu : 0 < u)
    (z : (∃ i : ℤ, x = i) → c ≤ u) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t ≤ d → c*t ≤ distZ (x+u*t) := by
  let n := ⌊x⌋
  have L : (n:ℝ) ≤ x := Int.floor_le _
  have U : x < n+1 := Int.lt_floor_add_one _
  have p : 0 < u+c := by linarith
  let D := (n+1-x)/(u+c)
  have P : 0 < D := div_pos (by linarith) p
  by_cases e : x = n
  · have g := z ⟨n,e⟩
    refine ⟨D,P,fun t ht h => away _ _ n ?_ ?_⟩
    · nlinarith
    · have := (le_div_iff₀ p).mp h
      nlinarith
  · refine ⟨min D ((x-n)/c),lt_min P (div_pos (sub_pos.mpr (lt_of_le_of_ne L (Ne.symm e))) hc),?_⟩
    intro t ht h
    obtain ⟨f,g⟩ := le_min_iff.mp h
    have := (le_div_iff₀ p).mp f
    have := (le_div_iff₀ hc).mp g
    apply away _ _ n <;> nlinarith

theorem converse (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v) (a : ℕ → ℝ)
    (sym : ∀ t r : ℝ, Good V a r (-t) ↔ Good V a r t) :
    ∀ v ∈ V, ∃ n : ℤ, 2*a v = n := by
  classical
  by_contra! fail
  let S := V.filter fun v => ¬ ∃ n : ℤ, 2*a v = n
  have ne : S.Nonempty := by
    obtain ⟨v,hv,g⟩ := fail
    exact ⟨v,Finset.mem_filter.mpr ⟨hv,not_exists.mpr g⟩⟩
  obtain ⟨v,hs,minimal⟩ := Finset.exists_min_image S id ne
  obtain ⟨hv,ha⟩ := Finset.mem_filter.mp hs
  obtain ⟨p,⟨j,hj⟩,pr⟩ := freeZero v (hp v hv) (a v) ha
  let c := (v:ℝ)+1/2
  have hc : 0 < c := by unfold c; positivity
  have H (u : ℕ) (hu : u ∈ V) : ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t ≤ d →
      c*t ≤ distZ (↑u*(-p)-a u+↑u*t) := by
    apply localBound _ _ _ hc (by exact_mod_cast hp u hu)
    rintro ⟨i,hi⟩
    rcases lt_trichotomy u v with e|e|e
    · have A : ∃ n : ℤ, 2*a u = n := by
        by_contra b
        exact (not_le.mpr e) (minimal u (Finset.mem_filter.mpr ⟨hu,b⟩))
      obtain ⟨n,hn⟩ := A
      exact (pr u (hp u hu) e ⟨-2*i-n,by push_cast; linarith⟩).elim
    · subst u
      exact (ha ⟨-i-j,by push_cast; linarith⟩).elim
    · have : (v:ℝ)+1 ≤ u := by exact_mod_cast (show v+1 ≤ u by omega)
      unfold c; linarith
  choose! d hd bound using H
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image V d ⟨v,hv⟩
  have pos := hd m hm
  have G : Good V a (c*d m) (-p+d m) := by
    intro u hu
    rw [mul_add,add_sub_right_comm]
    exact bound u hu _ pos (hmin u hu)
  have F := (sym _ _).mpr G v hv
  have g := F.trans (round_le _ j)
  rw [show (v:ℝ)*-(-p+d m)-a v-j = -(↑v*d m) by linarith,abs_neg,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) pos.le)] at g
  unfold c at g
  nlinarith
