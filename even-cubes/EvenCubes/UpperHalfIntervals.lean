module

public import EvenCubes.UpperHalfResidues

/-! # Summing the short-interval bounds on a set of rows

Work with counts multiplied by 2g. This clears both the parity factor
and the normalization of a row. -/

@[expose] public section
namespace EvenCubes.UpperHalf
open Finset Counts

variable {g n a b m : ℕ} [NeZero g] {V : Finset (ZMod g)} {A : Finset ℕ} {h ξ : ℝ}

def entries (A : Finset ℕ) (a b : ℕ) (i : ZMod g) :=
  (Ico a b).filter fun x => x ∈ A ∧ x % 2 = 1 ∧ (x : ZMod g) = i

private theorem trivial_bound (hg : Odd g) (hab : a ≤ b) (i : ZMod g) :
    2 * (g : ℝ) * #(entries A a b i) ≤ (b : ℝ) - a + 2*g := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast NeZero.pos g
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  rcases (entries A a b i).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he,card_empty,Nat.cast_zero,mul_zero]
    linarith
  let r := ((x-a : ℕ) : ZMod (2*g))
  have hs : #(entries A a b i) ≤ #(row (range (b-a)) r) := by
    apply card_le_card_of_injOn (fun v => v-a)
    · intro v hv
      obtain ⟨hx,_,hx2,hxi⟩ := mem_filter.mp hx
      obtain ⟨hv,_,hv2,hvi⟩ := mem_filter.mp hv
      rw [mem_Ico] at hx hv
      refine mem_row.mpr ⟨mem_range.mpr (by change v-a < b-a; omega),?_⟩
      have h2 : v ≡ x [MOD 2] := hv2.trans hx2.symm
      have h' := Nat.mod_lcm h2 ((ZMod.natCast_eq_natCast_iff v x g).mp (hvi.trans hxi.symm))
      rw [(Nat.coprime_two_left.mpr hg).lcm_eq_mul] at h'
      exact (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.sub hv.1 hx.1 h' (Nat.ModEq.refl _))
    · intro v hv w hw he
      have := (mem_Ico.mp (mem_filter.mp hv).1).1
      have := (mem_Ico.mp (mem_filter.mp hw).1).1
      change v-a = w-a at he
      omega
  have hu := (Nat.mul_le_mul_left (2*g) hs).trans (row_range r (b-a)).2
  have hu' := Nat.cast_le (α := ℝ) |>.mpr hu
  rw [Nat.cast_add,Nat.cast_sub hab] at hu'
  push_cast at hu'
  exact hu'

noncomputable def coeff (n : ℕ) (V : Finset (ZMod g)) :=
  (rate g * #V + (1 - rate g) * (loss g n * g))

noncomputable def total (A : Finset ℕ) (a b : ℕ) (V : Finset (ZMod g)) : ℝ :=
  ∑ i ∈ V, 2 * (g : ℝ) * #(entries A a b i)

private theorem short_bound (hg : Odd g) (hb : LocalBound n A g h ξ) (hξ : 1 ≤ ξ*n)
    (hv : V ⊆ units g n) (hab : a ≤ b) (hbn : b ≤ n) (hlen : (b:ℝ) - a ≤ h*n) :
    total A a b V ≤ coeff n V * ((b:ℝ) - a) + g * (2 * (g:ℝ) * (ξ*n)) := by
  classical
  obtain ⟨c,hc,hc'⟩ := hb a b hab hbn hlen
  let L := (b : ℝ) - a
  have hL : 0 ≤ L := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  have hg0 : (0 : ℝ) < g := by exact_mod_cast NeZero.pos g
  have hrate : 0 ≤ 1 - rate g := by unfold rate; split <;> norm_num
  let bad (i : ZMod g) := ¬ IsUnit (i-c)
  have hrow (i : ZMod g) (_ : i ∈ V) :
      2 * (g:ℝ) * #(entries A a b i) ≤ rate g * L +
        (if bad i then (1:ℝ) else 0) * ((1-rate g)*L) + 2*g*(ξ*n) := by
    by_cases hi : IsUnit (i-c)
    · rw [ite_eq_right (show ¬bad i from not_not.mpr hi),zero_mul,add_zero]
      have h' : (#(entries A a b i) : ℝ) ≤ rate g * L / (2*g) + ξ*n := hc' i hi
      apply le_trans (mul_le_mul_of_nonneg_left h' (by positivity))
      rw [mul_add,mul_div_cancel₀ _ (by positivity)]
    · rw [ite_eq_left (show bad i from hi),one_mul]
      apply le_trans (trivial_bound hg hab i)
      unfold L
      linarith [mul_le_mul_of_nonneg_left hξ hg0.le]
  apply le_trans (sum_le_sum hrow)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← sum_mul,sum_boole]
  have h₁ : (#(V.filter bad) : ℝ) ≤ loss g n * g := bad_bound hc hv
  have h₂ : (#V : ℝ) ≤ g := Nat.cast_le.mpr (by simpa [ZMod.card] using card_le_univ V)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hrate hL)
  have hξ' : 0 ≤ ξ*n := by linarith
  have h₄ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 2 * (g:ℝ) * (ξ*n))
  change _ ≤ coeff n V * L + _
  unfold coeff
  linarith only [h₃,h₄]

omit [NeZero g] in
private theorem total_split (A : Finset ℕ) (V : Finset (ZMod g)) (hab : a ≤ b) :
    total A 0 b V = total A 0 a V + total A a b V := by
  unfold total
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold entries
  rw [← Ico_union_Ico_eq_Ico (Nat.zero_le a) hab, filter_union,
    card_union_of_disjoint ((Ico_disjoint_Ico_consecutive 0 a b).mono
      (filter_subset ..) (filter_subset ..)), Nat.cast_add,mul_add]

theorem total_bound (hg : Odd g) (hb : LocalBound n A g h ξ) (hξ : 1 ≤ ξ*n)
    (hh : 0 < h) (hv : V ⊆ units g n) {k : ℕ}
    (hcap : m ≤ k * ⌊h*n⌋₊) (hm : m ≤ n) :
    total A 0 m V ≤ coeff n V * m + k * (g * (2 * (g:ℝ) * (ξ*n))) := by
  induction k generalizing m with
  | zero =>
    have he : m = 0 := by simpa using hcap
    simp [he,total,entries]
  | succ k ih =>
    let a := m - ⌊h*n⌋₊
    have ham : a ≤ m := Nat.sub_le ..
    have hak : a ≤ k * ⌊h*n⌋₊ := by
      rw [Nat.succ_mul] at hcap
      unfold a
      omega
    have hlen : (m:ℝ) - a ≤ h*n := by
      have he : m-a ≤ ⌊h*n⌋₊ := by unfold a; omega
      rw [← Nat.cast_sub ham]
      exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by positivity))
    rw [total_split A V ham,Nat.cast_succ]
    apply le_trans (add_le_add (ih hak (ham.trans hm)) (short_bound hg hb hξ hv ham hm hlen))
    exact le_of_eq (by ring)

end EvenCubes.UpperHalf
