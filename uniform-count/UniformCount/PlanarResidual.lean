module

public import UniformCount.PlanarSurvivors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Limit condition (9) in the moving coordinates. Use the original
deletion threshold, including all omitted types and the rounding loss.
No convergence of the marks or of the incidence lattice is needed. -/

public section
namespace UniformCount.Planar
open Finset Width

variable {I G W : Type} [Fintype I] [AddCommGroup G] [AddCommGroup W]
  {n r q : ℕ} {w : I → ℝ}

theorem residual (hn : 0 < n) (a : Fin r → G) (ι : ZMod q →+ G) (Q : ZMod q →+ W)
    (A : Finset (ZMod q)) (δ : ℝ)
    (ha : ∀ U : Finset (Fin r), (r:ℝ)-U.card ≤ δ →
      ∀ c ∈ A, ∃ T ⊆ U, T.Nonempty ∧ ∑ i ∈ T, a i = ι c)
    (E : I → Finset (Fin r)) (hd : Pairwise (Function.onFun Disjoint E))
    (v : I → Point) (f : Fin r → Point) (hf : ∀ i, ∀ p ∈ E i, f p = v i)
    (χ : Point →+ W)
    (hi : ∀ T ⊆ univ.biUnion E, ∀ c, ∑ i ∈ T, a i = ι c →
      ∃ z, ∑ i ∈ T, f i = n • z ∧ χ z = Q c)
    (hfit : ∀ i, (n:ℝ)*w i ≤ (E i).card)
    (hmass : (r:ℝ)+n+Fintype.card I ≤ δ+n*∑ i, w i)
    (t : I → ℝ) (ht : Fits w t) (hc : ∑ i, t i ≤ 1) (c : ZMod q) (h : c ∈ A) :
    ∃ b z, Fits (w-t) b ∧ Site (fun i => (v i).1) (fun i => (v i).2) b z ∧ χ z = Q c := by
  classical
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let d i := (n:ℝ)*(w i-t i)
  have pick (i) : ∃ V ⊆ E i, (V.card:ℝ) < d i ∧ d i ≤ V.card+1 := by
    have hp : 0 < d i := mul_pos hn' (sub_pos.mpr (ht i).2)
    have hle := Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_left
      (sub_le_self (w i) (ht i).1) hn'.le).trans (hfit i))
    change ⌈d i⌉₊ ≤ _ at hle
    obtain ⟨V,hV,he⟩ := exists_subset_card_eq (show ⌈d i⌉₊-1 ≤ (E i).card by omega)
    refine ⟨V,hV,?_,(Nat.le_ceil _).trans (by exact_mod_cast (show ⌈d i⌉₊ ≤ V.card+1 by omega))⟩
    by_contra! hbad
    have := Nat.ceil_le.mpr hbad
    have : 0 < ⌈d i⌉₊ := Nat.ceil_pos.mpr hp
    omega
  choose V hV hlt hle using pick
  let U := univ.biUnion V
  have hd' : (↑(univ : Finset I) : Set I).PairwiseDisjoint V :=
    fun i _ j _ h => (hd h).mono (hV i) (hV j)
  have size : (r:ℝ)-U.card ≤ δ := by
    have hsum := sum_le_sum (s := univ) fun i _ => hle i
    simp only [d,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
      nsmul_eq_mul,mul_one] at hsum
    unfold U
    rw [card_biUnion hd',Nat.cast_sum]
    linarith [mul_le_mul_of_nonneg_left hc hn'.le]
  obtain ⟨T,hT,_,he⟩ := ha U size c h
  have sub : U ⊆ univ.biUnion E := biUnion_subset.mpr fun i h =>
    (hV i).trans (subset_biUnion_of_mem _ h)
  obtain ⟨z,hz,hχ⟩ := hi T (hT.trans sub) c he
  let R i := (V i) ∩ T
  have union : univ.biUnion R = T := by
    ext p
    simp only [mem_biUnion,R,mem_inter]
    constructor
    · rintro ⟨_,_,_,h⟩; exact h
    intro hp
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp (hT hp)
    exact ⟨i,hi,h,hp⟩
  have hdis : (↑(univ : Finset I) : Set I).PairwiseDisjoint R :=
    fun i hi j hj h => (hd' hi hj h).mono inter_subset_left inter_subset_left
  have site (g : Point →+ ℤ) : dot (fun i => ((R i).card:ℝ)/n) (fun i => g (v i)) = g z := by
    rw [← union,sum_biUnion hdis] at hz
    have eq := congrArg g hz
    rw [map_nsmul] at eq; simp only [map_sum,nsmul_eq_mul] at eq
    have hs (i) : ∑ p ∈ R i, g (f p) = ((R i).card:ℤ)*g (v i) := by
      rw [sum_congr rfl (fun p hp => congrArg g (hf i p (hV i (mem_inter.mp hp).1))),
        sum_const,nsmul_eq_mul]
    simp_rw [hs] at eq
    have hr : (∑ i, ((R i).card:ℝ)*g (v i)) = (n:ℝ)*g z := by exact_mod_cast eq
    simp only [dot,div_mul_eq_mul_div,← sum_div,hr]
    field_simp
  refine ⟨_,z,fun i => ⟨div_nonneg (Nat.cast_nonneg _) hn'.le,?_⟩,
    ⟨site (AddMonoidHom.fst _ _),site (AddMonoidHom.snd _ _)⟩,hχ⟩
  rw [Pi.sub_apply,div_lt_iff₀ hn',mul_comm]
  exact (Nat.cast_le.mpr (card_le_card (show R i ⊆ V i from inter_subset_left))).trans_lt (hlt i)

end UniformCount.Planar
