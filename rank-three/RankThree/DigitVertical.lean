module

public import RankThree.PlaneLinearBlock
public import RankThree.TopGeometry
public import RankThree.BlocksResidue
public import RankThree.LineLift

/-! Lifting a zero-set label by one digit when the vertical line is long.
Fix p−1 vertical terms. Every quotient zero set outside the line is a
possible extra term for the signed-count argument on this fixed block. -/

public section
namespace RankThree
open Finset Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private def digit (p : ℕ) : ZMod p →+ ZMod (p*p) :=
  (AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp (kernelInclusion p p))

private theorem digit_nat (n : ℕ) : digit p n = ((p*n : ℕ) : ZMod (p*p)) := by
  simp [digit, kernelInclusion_natCast]

private theorem digit_zero (z : ZMod p) (h : digit p z = 0) : z = 0 := by
  rw [← ZMod.natCast_zmod_val z, digit_nat, ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val z, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos h

private def reduce (p : ℕ) : ZMod (p*p) →+* ZMod p :=
  ZMod.castHom (Nat.dvd_mul_right p p) _

private theorem digit_of_reduce_zero (z : ZMod (p*p)) (h : reduce p z = 0) :
    ∃ x, digit p x = z := by
  rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff] at h
  exact ⟨(z.val / p : ℕ), by rw [digit_nat, Nat.mul_div_cancel' h, ZMod.natCast_zmod_val]⟩

private theorem reduce_digit (x : ZMod p) : reduce p (digit p x) = 0 := by
  rw [← ZMod.natCast_zmod_val x, digit_nat, map_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_mul_right _ _

private theorem reduce_killed (z : ZMod (p*p)) (h : p • z = 0) : reduce p z = 0 := by
  rw [← ZMod.natCast_zmod_val z, nsmul_eq_mul, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos h

variable {ι G : Type} [DecidableEq ι] [Fintype G] [AddCommGroup G] [Module (ZMod p) G]

/-- A nonzero form together with a companion form separates points. -/
theorem plane_companion (hd : finrank (ZMod p) G = 2)
    (a : G →ₗ[ZMod p] ZMod p) (ha : a ≠ 0) :
    ∃ b : G →ₗ[ZMod p] ZMod p, ∀ x, a x = 0 → b x = 0 → x = 0 := by
  have hk := plane_kernel hd a ha
  have ht : (⊥ : Submodule (ZMod p) G) < a.ker := by
    refine bot_lt_iff_ne_bot.mpr ?_
    intro h
    rw [h, finrank_bot] at hk
    contradiction
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_lt ht
  obtain ⟨b, hb, _⟩ := Submodule.exists_le_ker_of_notMem hx'
  have hi : a.ker ⊓ b.ker < a.ker := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    exact hb (LinearMap.mem_ker.mp (Submodule.mem_inf.mp
      (show x ∈ a.ker ⊓ b.ker from he.symm ▸ hx)).2)
  have hz : a.ker ⊓ b.ker = ⊥ :=
    Submodule.finrank_eq_zero.mp (by have := Submodule.finrank_lt_finrank_of_lt hi; omega)
  refine ⟨b, fun z h1 h2 => ?_⟩
  have hm : z ∈ a.ker ⊓ b.ker :=
    Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr h1, LinearMap.mem_ker.mpr h2⟩
  rwa [hz, Submodule.mem_bot] at hm

omit [Fintype G] in
private theorem digit_linear (S Q : Finset ι) (y : ι → G) (a b : G →ₗ[ZMod p] ZMod p)
    (hy : ∀ i ∈ S, y i ≠ 0) (hab : ∀ x, a x = 0 → b x = 0 → x = 0)
    (hQ : Q ⊆ S) (hc : Q.card = p-1) (ha : ∀ i ∈ Q, a (y i) = 0)
    (u : ι → ZMod (p*p)) (hu : ∀ i ∈ S, reduce p (u i) = a (y i))
    (hz : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → ∑ i ∈ I, u i = 0) :
    ∃ l : G →ₗ[ZMod p] ZMod p, ∀ J ⊆ S, Disjoint Q J → a (∑ i ∈ J, y i) = 0 →
      ∑ i ∈ J, u i = digit p (l (∑ i ∈ J, y i)) := by
  have haux (i : ι) : ∃ z, i ∈ Q → digit p z = u i := by
    by_cases hi : i ∈ Q
    · obtain ⟨z, he⟩ := digit_of_reduce_zero _ ((hu i (hQ hi)).trans (ha i hi))
      exact ⟨z, fun _ => he⟩
    exact ⟨0, fun h => (hi h).elim⟩
  choose v hv using haux
  have hv' (I : Finset ι) (hi : I ⊆ Q) :
      digit p (∑ i ∈ I, v i) = ∑ i ∈ I, u i := by
    rw [map_sum]
    exact sum_congr rfl (fun i h => hv i (hi h))
  have ha' (I : Finset ι) (hi : I ⊆ Q) : a (∑ i ∈ I, y i) = 0 := by
    rw [map_sum]
    exact sum_eq_zero fun i h => ha i (hi h)
  have hn := signedCount_line Q (fun i => b (y i))
    (fun i h e => hy i (hQ h) (hab _ (ha i h) e)) hc
  obtain ⟨f, hf⟩ := block_linear Q (fun i => b (y i)) v
    (by rw [finrank_self, one_mul, hc]) hn (by
      intro I hi hb
      apply digit_zero
      rw [hv' I hi]
      exact hz I (hi.trans hQ) (hab _ (ha' I hi) (by rwa [map_sum])))
  refine ⟨f.comp b, fun J hj hd he => ?_⟩
  obtain ⟨z, ez⟩ := digit_of_reduce_zero (∑ i ∈ J, u i) (by
    rw [map_sum, sum_congr rfl (fun i h => hu i (hj h)), ← map_sum, he])
  rw [← ez, LinearMap.comp_apply]
  congr 1
  apply hf
  intro I hi hb
  apply digit_zero
  rw [map_add, hv' I hi, ez, ← sum_union (hd.mono_left hi)]
  apply hz _ (union_subset (hi.trans hQ) hj)
  rw [sum_union (hd.mono_left hi)]
  apply hab
  · rw [map_add, ha' I hi, he, zero_add]
  · rw [map_add, map_sum]
    exact hb

theorem no_digit_vertical (hd : finrank (ZMod p) G = 2) (S : Finset ι) (y : ι → G)
    (hy : ∀ i ∈ S, y i ≠ 0) (_hs : 3*p-1 ≤ S.card)
    (hline : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      (S.filter fun i => y i ∈ V).card ≤ 2*p-2 ∧ 2*p-1 ≤ (S.filter fun i => y i ∉ V).card)
    (a : G →ₗ[ZMod p] ZMod p) (x : ι → ℤ) (hx : ∀ i ∈ S, (x i : ZMod p) = a (y i))
    (hz : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → (p:ℤ)^2 ∣ ∑ i ∈ I, x i)
    (hvert : p ≤ (S.filter fun i => a (y i) = 0).card) :
    ∀ i ∈ S, (x i : ZMod p) = 0 := by
  by_cases ha : a = 0
  · intro i hi
    rw [hx i hi, ha, LinearMap.zero_apply]
  obtain ⟨b, hab⟩ := plane_companion hd a ha
  obtain ⟨Q, hQ, hc⟩ := exists_subset_card_eq ((Nat.sub_le p 1).trans hvert)
  have hQS := hQ.trans (filter_subset _ _)
  have haQ (i) (hi : i ∈ Q) := (mem_filter.mp (hQ hi)).2
  let u := fun i => (x i : ZMod (p*p))
  have hu (i) (hi : i ∈ S) : reduce p (u i) = a (y i) := by
    rw [show u i = (x i : ZMod (p*p)) from rfl, map_intCast, hx i hi]
  obtain ⟨l, hl⟩ := digit_linear S Q y a b hy hab hQS hc haQ u hu (by
    intro I hi he
    unfold u
    rw [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul, ← pow_two]
    exact hz I hi he)
  let T := S.filter (fun i => y i ∉ a.ker)
  have hT : T ⊆ S := filter_subset _ _
  have hdis : Disjoint Q T := disjoint_left.mpr fun i hi ht =>
    (mem_filter.mp ht).2 (LinearMap.mem_ker.mpr (haQ i hi))
  let c i := u i - digit p (l (y i))
  have hsize : 2*p-1 ≤ T.card := (hline a.ker (plane_kernel hd a ha)).2
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨χ, r, hr, hr', _⟩ := line_lift_full (M := 0) (Nat.dvd_mul_right p p)
    le_rfl (by have := Nat.mul_pos hp hp; omega) (fun i => a (y i))
    (fun i hi => mt LinearMap.mem_ker.mpr (mem_filter.mp hi).2) hsize c (fun _ => 0) (by
      intro I hi he
      refine ⟨by simp, ?_⟩
      have hs := hl I (hi.trans hT) (hdis.mono_right hi) (by rwa [map_sum])
      unfold c
      rw [Int.cast_zero, sum_sub_distrib, ← map_sum, ← map_sum, hs, sub_self])
  intro i hi
  rw [hx i hi]
  by_contra hne
  have hit : i ∈ T := mem_filter.mpr ⟨hi, mt LinearMap.mem_ker.mp hne⟩
  have hi' := hr i hit
  have hb := abs_le.mp (hr' i hit)
  rw [show r i = 0 by omega, Int.cast_zero, eq_comm, sub_eq_zero] at hi'
  have hz' : p • c i = 0 := by
    rw [hi', ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  have he := reduce_killed _ hz'
  unfold c at he
  rw [map_sub, reduce_digit, sub_zero, hu i hi] at he
  exact hne he

end RankThree
