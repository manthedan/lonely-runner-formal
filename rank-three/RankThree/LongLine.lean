module

public import RankThree.Factor
public import RankThree.Flag
public import RankThree.FiberWeight
public import RankThree.LineCancel

/-! A quotient plane containing a line with at least 2p−1 terms. -/

public section
namespace RankThree
open Finset Module
open scoped Classical

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] {p q : ℕ}
  [Fact p.Prime] [Module (ZMod p) G]

theorem long_line (W V : Submodule (ZMod p) G) (hd : finrank (ZMod p) G = 3)
    (hw : finrank (ZMod p) W = 1) (hv : finrank (ZMod p) V = 2) (hwv : W ≤ V)
    (S T : Finset ι) (hst : Disjoint S T) (y : ι → G)
    (hy : ∀ i ∈ S, y i ∈ V ∧ y i ∉ W) (ht : ∀ i ∈ T, y i ∉ V)
    (hs : 2*p-1 ≤ S.card) {M : ℤ} (hm : 0 ≤ M) (he : 1400*M < ((p*q : ℕ) : ℤ))
    (f : Finset ι → ℤ) (c : ι → ZMod (p*q))
    (hc : ∀ J ⊆ S ∪ T, ∑ i ∈ J, y i ∈ W →
      |f J| ≤ M ∧ (f J : ZMod (p*q)) = ∑ i ∈ J, c i)
    (d : ℕ) (F : G × ℤ → ZMod p) (hF : DiffDegree d F)
    (hT : d + 2*(p-1) < (S ∪ T).card) :
    ∑ J ∈ (S ∪ T).powerset, (if (∑ i ∈ J, y i) ∈ W then
      (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0 := by
  have hq : 1 ≤ q := by by_contra! hh; rw [show q = 0 by omega, mul_zero] at he; omega
  obtain ⟨l, hl⟩ := flag_form W V hw hv hwv
  let a (i : ι) := l (y i)
  have ha (i) (hi : i ∈ S) : a i ≠ 0 := mt (hl _ (hy i hi).1).mp (hy i hi).2
  have hf (I : Finset ι) (hi : I ⊆ S) (hz : ∑ i ∈ I, a i = 0) :
      |f I| ≤ M ∧ (f I : ZMod (p*q)) = ∑ i ∈ I, c i := by
    apply hc _ (hi.trans subset_union_left)
    apply (hl _ (V.sum_mem fun i h => (hy i (hi h)).1)).mp
    rwa [map_sum]
  obtain ⟨χ, x, hx, _, hsum⟩ := line_lift_full (Nat.dvd_mul_right p q) hm (by omega) a ha hs c f hf
  have hb := signed_weight a S ha hs x M hm (fun I hi hz => by
    rw [← hsum I hi hz]
    exact (hf I hi hz).1)
  let ψ := χ.comp l.toAddMonoidHom
  have hz (g) (hg : g ∈ W) : ψ g = 0 := by
    change χ (l g) = 0
    rw [(hl g (hwv hg)).mpr hg, map_zero]
  obtain ⟨g, hg, hsplit⟩ := factor_weights W V hwv S T hst y (fun i hi => (hy i hi).1)
    (flag_cover W V hw hv hwv S y hy (by omega)) (by omega) c f hc ψ hz x hx hb
  apply split_cancel W V hd hw hv hwv S T hst y (fun i hi => (hy i hi).1)
    f x g hsplit d F hF hT
  intro k R hR hdeg
  have hk : k + (3-finrank (ZMod p) V)*(p-1) < T.card := by rw [hv]; omega
  rcases lt_or_ge k p with hlt | hge
  · exact short_cancel V hd hq T y g _ (fun J hj hy => (hg J hj hy).2) k R hR hk hlt
  exact line_cancel V hd hv (M := 7*M) (by omega) (by omega) T y ht g _ hg k hge R hR hk

end RankThree
