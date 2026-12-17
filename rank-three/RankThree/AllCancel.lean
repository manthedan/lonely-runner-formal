module

public import RankThree.Conclusion
public import RankThree.ZeroExtend

/-! Cancellation for arbitrary lengths. Realize the plane as a quotient
of the three-dimensional ambient space, then remove the zero positions. -/

public section
namespace RankThree
open Finset Module
open scoped Classical

theorem all_cancel : ∃ C : ℕ, 1 ≤ C ∧ ∀ {p q : ℕ} [Fact p.Prime] (_hq : 1 ≤ q)
    {ι : Type} [DecidableEq ι] (S : Finset ι) (y : ι → ZMod p × ZMod p)
    (M : ℤ) (_hm : 0 ≤ M) (_he : (C:ℤ)*M < ((p*q : ℕ):ℤ))
    (c : ι → ZMod (p*q)) (f : Finset ι → ℤ),
    (∀ I ⊆ S, ∑ i ∈ I, y i = 0 → |f I| ≤ M ∧ (f I : ZMod (p*q)) = ∑ i ∈ I, c i) →
    ∀ (d : ℕ) (F : ℤ → ZMod p), DiffDegree d F → d+2*(p-1) < S.card →
    ∑ I ∈ S.powerset, (if ∑ i ∈ I, y i = 0 then (-1 : ZMod p)^I.card * F (f I) else 0) = 0 := by
  obtain ⟨C,_,hC,h⟩ := uniform_lift_at
  refine ⟨C, by omega, ?_⟩
  intro p q hp hq ι _ S y M hm he c f hf
  have hb : 1400*M < ((p*q : ℕ):ℤ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega : (1400:ℤ) ≤ C) hm) he
  refine zero_extend S y M hm (by omega) c f hf ?_
  intro T ht hy d F hF hd
  let l := LinearMap.snd (ZMod p) (ZMod p) (ZMod p × ZMod p)
  let W := l.ker
  let z : ι → Space p := fun i => (0, y i)
  have hw : finrank (ZMod p) W = 1 := by
    have hr : LinearMap.range l = ⊤ := LinearMap.range_eq_top.mpr fun y => ⟨(0,y),rfl⟩
    have := l.finrank_range_add_finrank_ker
    rw [hr, finrank_top] at this
    simp only [finrank_prod, finrank_self] at this
    unfold W
    omega
  have hz (I : Finset ι) : ∑ i ∈ I, z i ∈ W ↔ ∑ i ∈ I, y i = 0 := by
    rw [LinearMap.mem_ker, map_sum]
    rfl
  have hc (I : Finset ι) (hi : I ⊆ T) (hI : ∑ i ∈ I, z i ∈ W) :=
    hf I (hi.trans ht) ((hz I).mp hI)
  have hF' := hF.comp (AddMonoidHom.snd (Space p) ℤ)
  by_cases hpd : p ≤ d
  · have hh := plane_at hm hb (h hq M hm he T.card) W hw T le_rfl z hy f c hc d hpd _ hF' hd
    simp only [hz] at hh
    exact hh
  · have hh := short_cancel W (by simp [finrank_prod]) hq T z f c
      (fun I hi hI => (hc I hi hI).2) d _ hF' (by rw [hw]; exact hd) (by omega)
    simp only [hz] at hh
    exact hh

end RankThree
