module

public import UniformCount.MomentCarry
public import UniformCount.LatticeRound
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Nonseparation of supported sites from the origin in any rank.
Only finitely many pairs of supports and sites matter. For each pair
avoid the prime equal to the order in the corresponding quotient. -/

public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

theorem saturation_cutoff (y : I → J → ℤ) (w : I → ℝ) :
    ∃ B : ℕ, ∀ p > B, p.Prime → ∀ (S : Finset I) (x : J → ℤ) (t : S → ℝ),
      (∀ i, 0 < t i ∧ t i < w i) → (∀ j, ∑ i : S, t i * y i j = (x j : ℝ)) →
      p • x ∈ (eval (fun i : S => y i)).range → x ∈ (eval (fun i : S => y i)).range := by
  classical
  let b (S : Finset I) (j : J) := ⌈∑ i : S, w i * |(y i j : ℝ)|⌉
  let E (S) := Fintype.piFinset (fun j => Icc (-b S j) (b S j))
  let H (S : Finset I) := (eval (fun i : S => y i)).range
  let d (S) (x) := addOrderOf (QuotientAddGroup.mk' (H S) x)
  refine ⟨univ.sup (fun S => (E S).sup (d S)),?_⟩
  intro p hp hp' S x t ht he hx
  have hbox : x ∈ E S := by
    refine Fintype.mem_piFinset.mpr fun j => mem_Icc.mpr (abs_le.mp ?_)
    have h : |(x j : ℝ)| ≤ (b S j : ℝ) := by
      rw [← he]
      apply (abs_sum_le_sum_abs ..).trans
      apply le_trans _ (Int.le_ceil _)
      exact sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_pos (ht i).1]
        exact mul_le_mul_of_nonneg_right (ht i).2.le (abs_nonneg _)
    exact_mod_cast h
  have hd : d S x < p := (le_sup (f := d S) hbox).trans_lt
    ((le_sup (f := fun S => (E S).sup (d S)) (mem_univ S)).trans_lt hp)
  have hdiv : d S x ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
    rw [← map_nsmul]; exact (QuotientAddGroup.eq_zero_iff _).mpr hx)
  have h1 : d S x = 1 := ((Nat.dvd_prime hp').mp hdiv).resolve_right hd.ne
  have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show d S x ∣ 1 by rw [h1])
  rw [one_smul] at hz
  exact (QuotientAddGroup.eq_zero_iff _).mp hz

omit [Fintype I] [Fintype J] in
theorem copy_sum [DecidableEq I] (y : I → J → ℤ) (k : I → ℕ) (T : Finset (Σ i, Fin (k i))) :
    let S := T.image Sigma.fst
    ∃ u : S → ℕ, (∀ i, 0 < u i ∧ u i ≤ k i) ∧ (∑ i, u i) = T.card ∧
      eval (fun i : S => y i) (fun i => (u i : ℤ)) = ∑ p ∈ T, y p.1 := by
  classical
  intro S
  let W (i : I) := T.filter fun p => p.1 = i
  refine ⟨fun i => (W i).card,fun i => ?_,?_,?_⟩
  · obtain ⟨p,hp,he⟩ := mem_image.mp i.property
    refine ⟨card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,he⟩⟩,?_⟩
    have sub : W i ⊆ univ.image (fun u : Fin (k i) => (⟨i.val,u⟩ : Σ j, Fin (k j))) := by
      rintro ⟨j,t⟩ h
      have e : j = i.val := (mem_filter.mp h).2
      subst j
      exact mem_image_of_mem _ (mem_univ _)
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  · rw [sum_coe_sort S (fun i => (W i).card)]
    exact (card_eq_sum_card_fiberwise (f := Sigma.fst) (t := S)
      (fun i hi => mem_image_of_mem _ hi)).symm
  change ∑ i : S, ((W i).card:ℤ) • y i = _
  rw [sum_coe_sort S (fun i => ((W i).card:ℤ) • y i),
    ← sum_fiberwise_of_maps_to' (s := T) (t := S) (g := Sigma.fst)
      (fun _ h => mem_image_of_mem _ h) y]
  simp [W]

set_option maxHeartbeats 800000 in
theorem supported_moment (y : I → J → ℤ) (w : I → ℝ)
    (P : MvPolynomial J ℤ) (h0 : MvPolynomial.eval 0 P ≠ 0)
    (hm : (Fintype.card J:ℝ) + P.totalDegree < ∑ i, w i) :
    ∃ S : Finset I, S.Nonempty ∧ ∃ (z : S → ℤ) (t : S → ℝ),
      (∀ i, 0 < t i ∧ t i < w i) ∧
      (∀ j, ∑ i : S, t i * y i j = ↑(∑ i : S, z i * y i j : ℤ)) ∧
      MvPolynomial.eval (fun j => ∑ i : S, z i * y i j) P ≠ 0 := by
  classical
  obtain ⟨B,hB⟩ := saturation_cutoff y w
  let r := Fintype.card J
  let d := P.totalDegree
  have hgap : 0 < (∑ i, w i) - (r+d:ℝ) := sub_pos.mpr hm
  obtain ⟨N,hN⟩ := exists_nat_gt (Fintype.card I / ((∑ i, w i) - (r+d:ℝ)))
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (N+B+(MvPolynomial.eval 0 P).natAbs+1)
  have hpp : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
  have hnot : ((MvPolynomial.eval 0 P : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hdiv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
    rw [Int.natAbs_natCast] at hdiv
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) hdiv
    omega
  let k (i : I) := ⌈(p:ℝ)*w i⌉₊ - 1
  have length : r*(p-1)+p*d < (univ : Finset (Σ i, Fin (k i))).card := by
    have hlen (i : I) : (p:ℝ)*w i ≤ k i + (1:ℝ) := by
      apply (Nat.le_ceil _).trans
      exact_mod_cast (show ⌈(p:ℝ)*w i⌉₊ ≤ k i+1 by unfold k; omega)
    have hsum := sum_le_sum (s := univ) fun i _ => hlen i
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hsum
    have hlarge := (div_lt_iff₀ hgap).mp (hN.trans_le (Nat.cast_le.mpr (show N ≤ p by omega)))
    have h : (r:ℝ)*p+p*d < ∑ i, (k i:ℝ) := by linarith
    rw [card_univ,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _).trans_lt
      (show r*p+p*d < ∑ i, k i by exact_mod_cast h)
  obtain ⟨T,_,hne,x,hx,hP⟩ := avoid_polynomial hpr P hnot
    (fun i : Σ i, Fin (k i) => y i.1) univ length
  let S := T.image Sigma.fst
  obtain ⟨u,hu,_,he⟩ := copy_sum y k T
  let v (i : S) := y i
  have hv : eval v (fun i => (u i : ℤ)) = p • x := he.trans hx
  let t (i : S) := (u i : ℝ)/p
  have ht (i : S) : 0 < t i ∧ t i < w i := by
    have hl : u i+1 ≤ ⌈(p:ℝ)*w i⌉₊ := by have := hu i; unfold k at this; omega
    refine ⟨div_pos (Nat.cast_pos.mpr (hu i).1) hpp,(div_lt_iff₀ hpp).mpr ?_⟩
    rw [mul_comm]
    exact lt_of_not_ge fun h => by have := Nat.ceil_le.mpr h; omega
  have ht' (j : J) : ∑ i : S, t i * y i j = (x j : ℝ) := by
    have h := congrFun hv j
    rw [eval_apply,Pi.smul_apply,nsmul_eq_mul] at h
    have h' : ∑ i : S, (u i:ℝ) * y i j = (p:ℝ)*x j := by exact_mod_cast h
    simp only [t,div_mul_eq_mul_div,← sum_div,h']
    field_simp
  obtain ⟨z,hz⟩ := hB p (by omega) hpr S x t ht ht' ⟨_,hv⟩
  have eq (j : J) : ∑ i : S, z i * y i j = x j := (eval_apply v z j).symm.trans (congrFun hz j)
  exact ⟨S,hne.image _,z,t,ht,fun j => by rw [eq]; exact ht' j,by rwa [funext eq]⟩

end UniformCount.Columns
