module

public import EvenCubes.Direction
public import EvenCubes.LocalBound

/-! # The admissible population in an oriented interval (§2) -/

@[expose] public section
namespace EvenCubes.Screen
open Finset Counts Marking

variable {n L b t m M : ℕ} {κ : ℝ} {A : Finset ℕ}

theorem gcd_val {g : ℕ} [NeZero M] (hd : g ∣ M) (hm : g ∣ m) :
    g ∣ (m : ZMod M).val := by
  rw [ZMod.val_natCast,Nat.dvd_mod_iff hd]
  exact hm

/-- Record both the large-mean profile and the half-support bound. -/
private theorem at_total (hL : 1 ≤ κ*L) (hκ : 0 < κ)
    (hM : M = period L b) [NeZero M] (hb : ((M:ℝ)+6)*M ≤ κ*t)
    (hm : Ready n L t A κ m) (ho : Odd m) (hc : m.Coprime b)
    (he : (m : ZMod M) ∈ eligibleClasses M) :
    ∃ (g : ℕ) (_ : NeZero g) (Z : Finset ℕ), g ∣ M ∧ g ∣ m ∧ 1 < g ∧
      Window t m A Z κ ∧ 2 * #(Z.image (Nat.cast : ℕ → ZMod g)) ≤ g ∧
      6 * #(nonunitRows g) ≤ g ∧ 11 * #(shifts (localF t m A Z κ : ZMod g → ℝ) (8*κ)) ≤ 4*g := by
  obtain ⟨_,Z,w,hz⟩ := hm
  have hodd : Odd M := hM.symm ▸ odd L b
  have hh : Complete m M L := by subst M; exact complete_eligible ho hc he
  let g := m.gcd M
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ w.total
  let : NeZero g := ⟨hg.ne'⟩
  have hgM : g ∣ M := Nat.gcd_dvd_right ..
  have hgm : g ∣ m := Nat.gcd_dvd_left ..
  obtain ⟨hcop,hu⟩ := eligible_row_bound hodd he hgM (gcd_val hgM hgm)
  have hbud : (3:ℝ)*g ≤ κ*t := by
    have hl := Nat.le_of_dvd (NeZero.pos M) hgM
    exact le_trans (mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) M])
      (Nat.cast_le.mpr hl) (by positivity) (by positivity)) hb
  have P := (w.profile (RingHom.id (ZMod g)) hgm hbud (hh.tests hz).1
    (hh.small w.total hκ hL)).toProfile
  have hmean : (g:ℝ)/3 < ∑ i : ZMod g, localF t m A Z κ i := by
    linarith [w.mean (g:=g),mul_pos hκ (Nat.cast_pos.mpr hg : (0:ℝ)<g)]
  exact ⟨g,inferInstance,Z,hgM,hgm,by have := P.order_ne_one hmean; omega,w,
    P.support_bound (Odd.of_dvd_nat hodd hgM) hmean hu,hu,P.shifts_card hcop w.mean⟩

theorem population (hL : 1 ≤ κ*L) (hκ : 0 < κ)
    (hM : M = period L b) [NeZero M] (hb : ((M:ℝ)+6)*M ≤ κ*t)
    (X : Finset (ZMod M)) (he : X ⊆ eligibleClasses M)
    (rep : ∀ x ∈ X, ∃ m : ℕ, (m : ZMod M) = x ∧ Ready n L t A κ m ∧ Odd m ∧ m.Coprime b) :
    NearbyTests X := by
  classical
  intro x hx
  obtain ⟨m,rfl,hm,ho,hc⟩ := rep x hx
  obtain ⟨g,hg,Z,hgM,hgm,hgt,w,_,hu,hd⟩ := at_total hL hκ hM hb hm ho hc (he hx)
  let V := univ.filter fun i : ZMod g => IsUnit i ∧ Witness t g A κ i
  have unit : ∀ i ∈ V, IsUnit i := fun _ hi => (mem_filter.mp hi).2.1
  refine ⟨g,hgM,gcd_val hgM hgm,hgt,nonunitRows g,V,?_,hu,?_,unit,?_⟩
  · exact disjoint_left.mpr fun i hi hj => mem_nonunitRows.mp hi (unit i hj)
  · apply projection_size unit hd
    intro i hi hj
    exact w.shift (unit i hi) (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.2
  · intro y hy
    obtain ⟨r,rfl,hr,hor,hcr⟩ := rep y hy
    rw [mem_lift,ZMod.cast_natCast hgM,mem_union,mem_nonunitRows]
    by_cases hi : IsUnit (r : ZMod g)
    · obtain ⟨d,hd,Y,hdM,hdr,_,w',hs,_,_⟩ := at_total hL hκ hM hb hr hor hcr (he hy)
      refine Or.inr (mem_filter.mpr ⟨mem_univ _,hi,r,d,hd,Y,w',rfl,
        ((ZMod.isUnit_iff_coprime ..).mp hi).of_dvd_left hdr,hs,?_⟩)
      have h₁ := Nat.le_of_dvd (NeZero.pos M) hdM
      have h₂ := Nat.le_of_dvd (NeZero.pos M) hgM
      exact le_trans (by gcongr) hb
    exact Or.inl hi

end EvenCubes.Screen
