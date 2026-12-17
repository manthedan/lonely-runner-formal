module

public import CoprimeThirds.DescentBase

/-!
# Compactness of admissible density profiles

For a fixed modulus the profiles live in a compact cube. Constraints
are closed, including the requirement of a prescribed amount of mass
on a chosen subset. If extremizers give that subset zero mass, the
restricted maximum has a strictly positive gap from the extremal value.
-/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank
open Finset

variable {m n : ℕ}

def Constraints (Q : ℝ) (f : ZMod m → ℝ) : Prop :=
  ∀ i j : ZMod m, Nat.Coprime (i.val.gcd j.val) m →
    L Q (f i) + L Q (f j) + L Q (f (i+j)) ≤ 1

lemma closed_constraints (m : ℕ) (Q : ℝ) :
    IsClosed {f : ZMod m → ℝ | Constraints Q f} := by
  simp only [Constraints,Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  apply isClosed_le _ continuous_const
  unfold L
  fun_prop

variable [NeZero m]

lemma mass_gap (Q M : ℝ) (R : Finset (ZMod m))
    (hrigid : ∀ f : ZMod m → ℝ, UnitRow f → Constraints Q f →
      M ≤ ∑ i, f i → ∀ i ∈ R, f i = 0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : ZMod m → ℝ, UnitRow f → Constraints Q f →
      M ≤ (∑ i, f i) + δ * m → (∑ i ∈ R, f i) ≤ ε := by
  let K : Set (ZMod m → ℝ) :=
    Set.Icc 0 1 ∩ {f | Constraints Q f} ∩ {f | ε ≤ ∑ i ∈ R, f i}
  have hK : IsCompact K :=
    (isCompact_Icc.inter_right (closed_constraints m Q)).inter_right
      (isClosed_le continuous_const (by fun_prop))
  have inside (f : ZMod m → ℝ) (hu : UnitRow f) (hv : Constraints Q f)
      (hx : ε < ∑ i ∈ R, f i) : f ∈ K :=
    ⟨⟨⟨fun i => (hu i).1,fun i => (hu i).2⟩,hv⟩,hx.le⟩
  rcases K.eq_empty_or_nonempty with h | h
  · refine ⟨1,one_pos,fun f hu hv _ => le_of_not_gt fun hx => ?_⟩
    have := inside f hu hv hx
    rw [h] at this
    exact this
  obtain ⟨g,hg,hmax⟩ := hK.exists_isMaxOn (f := fun f => ∑ i, f i) h
    (Continuous.continuousOn (by fun_prop))
  have hlt : ∑ i, g i < M := by
    by_contra! hle
    have hu : UnitRow g := fun i => ⟨hg.1.1.1 i,hg.1.1.2 i⟩
    have hz : (∑ i ∈ R, g i) = 0 := sum_eq_zero (hrigid g hu hg.1.2 hle)
    exact he.not_ge ((show ε ≤ ∑ i ∈ R, g i from hg.2).trans_eq hz)
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  refine ⟨(M - ∑ i, g i)/2/m,by have := sub_pos.mpr hlt; positivity,?_⟩
  intro f hu hv hle
  by_contra! hx
  have hfg : ∑ i, f i ≤ ∑ i, g i := hmax (inside f hu hv hx)
  rw [div_mul_cancel₀ _ hm.ne'] at hle
  linarith only [hle,hfg,hlt]

omit [NeZero m] in
lemma density_sum (hd : m ∣ n) (A : Finset (ZMod n)) (R : Finset (ZMod m)) :
    (∑ i ∈ R, density A hd i) =
      (↑(#(A.filter fun x => ZMod.castHom hd (ZMod m) x ∈ R)) : ℝ) / (↑(n/m : ℕ) : ℝ) := by
  rw [← sum_card_fiberwise_eq_card_filter]
  simp only [density,fiber,Nat.cast_sum,sum_div]

lemma density_total (hd : m ∣ n) (A : Finset (ZMod n)) :
    (∑ i, density A hd i) = (#A : ℝ) / (↑(n/m : ℕ) : ℝ) := by
  rw [density_sum,filter_true_of_mem (fun _ _ => mem_univ _)]

end CoprimeThirds.Rank
