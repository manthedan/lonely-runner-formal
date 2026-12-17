module

public import CoprimeThirds.LiftCount
public import CoprimeThirds.UniformRemovalProof

/-! Project all three sets of deletions back to the original cyclic group. -/

@[expose] public section
namespace CoprimeThirds
open Finset Lift

def Tested {n : ℕ} (B : ℕ) (A : Finset (ZMod n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x+y ∈ A →
    ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p ∣ n ∧ p ∣ x.val ∧ p ∣ y.val

lemma Tested.free {n B : ℕ} {A : Finset (ZMod n)} (h : Tested B A) : Free A := by
  intro x hx y hy hz
  obtain ⟨p,hp,_,hd,hx',hy'⟩ := h x hx y hy hz
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_gcd hx' hy') hd

theorem directed_removal (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) [NeZero n], ∀ A : Finset (ZMod n),
      ((triples A).card : ℝ) ≤ δ * n^2 →
      ∃ S ⊆ A, Tested B S ∧ ((A \ S).card : ℝ) ≤ ε * n := by
  obtain ⟨B,δ,hδ,hr⟩ := uniformRemoval (ε/39) (by positivity)
  refine ⟨B,δ,hδ,?_⟩
  intro n inst A hc
  have hn := NeZero.pos n
  have hl : (#(testedPairs (13*n) n (labels A)) : ℝ) < δ * (↑(13*n) : ℝ)^2 := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr (count A)
    push_cast at hh ⊢
    linarith only [hh,hc,show 0 < δ * (n : ℝ)^2 by positivity]
  obtain ⟨D,hD,ht⟩ := hr (13*n) n (by omega) (dvd_mul_left ..) _ (positive A) hl
  let E := D 0 ∪ D 1 ∪ D 2
  let F := E.image (Nat.cast : ℕ → ZMod n)
  refine ⟨A \ F,sdiff_subset,?_,?_⟩
  · have retain (i : Fin 3) (v : ℕ) (hv : n ≤ v ∧ v < 4*n) (ha : (v : ZMod n) ∈ A \ F) :
        v ∈ labels A \ D i := by
      refine mem_sdiff.mpr ⟨mem_union_left _ (mem_filter.mpr
        ⟨mem_Ico.mpr hv,(mem_sdiff.mp ha).1⟩),?_⟩
      intro hh
      apply (mem_sdiff.mp ha).2
      apply mem_image_of_mem
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ hh)
      · exact mem_union_left _ (mem_union_right _ hh)
      · exact mem_union_right _ hh
    intro x hx y hy hz
    have xv := x.val_lt
    have yv := y.val_lt
    have hx' := retain 0 (n+x.val) (by omega) (by simpa using hx)
    have hy' := retain 1 (n+y.val) (by omega) (by simpa using hy)
    have hz' := retain 2 (n+x.val+(n+y.val)) (by omega) (by simpa using hz)
    obtain ⟨p,hp,hB,hpn,hpx,hpy⟩ := ht _ hx' _ hy' (by
      rw [Nat.mod_eq_of_lt (by omega : n+x.val+(n+y.val) < 13*n)]
      exact hz')
    exact ⟨p,hp,hB,hpn,(Nat.dvd_add_right hpn).mp hpx,(Nat.dvd_add_right hpn).mp hpy⟩
  · have hsub : A \ (A \ F) ⊆ F := by grind
    have he' : #E ≤ #(D 0) + #(D 1) + #(D 2) :=
      (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
    have hh := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hsub).trans
      ((show #F ≤ #E from card_image_le).trans he'))
    push_cast at hh hD
    linarith only [hh,hD 0,hD 1,hD 2]

end CoprimeThirds
