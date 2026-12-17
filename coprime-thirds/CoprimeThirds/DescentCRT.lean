module

public import CoprimeThirds.DescentBase
public import CoprimeThirds.RankUnordered

/-! # Descent by a prime factor

Use the Chinese remainder isomorphism in both directions. The single
exception to the sum constraint comes from the zero pair in the new
prime coordinate. -/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank
open Finset

variable {n m p : ℕ} [NeZero n] [NeZero m] [NeZero p] {Q : ℝ}

def liftRow (A : Finset (ZMod n)) (hd : m*p ∣ n) (hc : Nat.Coprime m p) (i : ZMod m)
    (x : ZMod p) : ℝ :=
  density A hd ((ZMod.chineseRemainder hc).symm (i,x))

omit [NeZero m] [NeZero p] in
lemma project (hd : m*p ∣ n) (hm : m ∣ n) (hp : p ∣ n)
    (hc : Nat.Coprime m p) (x : ZMod n) :
    ZMod.chineseRemainder hc (ZMod.castHom hd (ZMod (m*p)) x) =
      (ZMod.castHom hm (ZMod m) x,ZMod.castHom hp (ZMod p) x) := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast,map_natCast,map_natCast]
  rfl

omit [NeZero m] in
lemma liftRow_mean (A : Finset (ZMod n)) (hd : m*p ∣ n) (hc : Nat.Coprime m p)
    (hm : m ∣ n) (i : ZMod m) :
    mean (liftRow A hd hc i) = density A hm i := by
  have hp := (dvd_mul_left p m).trans hd
  have hcounts : (∑ x : ZMod p,
      #(fiber A hd ((ZMod.chineseRemainder hc).symm (i,x)))) = #(fiber A hm i) := by
    have hf (x : ZMod p) : fiber A hd ((ZMod.chineseRemainder hc).symm (i,x)) =
        (fiber A hm i).filter (fun z => ZMod.castHom hp (ZMod p) z = x) := by
      ext z
      simp only [fiber,mem_filter,and_assoc]
      rw [← (ZMod.chineseRemainder hc).injective.eq_iff (a := ZMod.castHom hd (ZMod (m*p)) z),
        RingEquiv.apply_symm_apply, project hd hm hp hc,Prod.mk.injEq]
    simp_rw [hf]
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ _ => mem_univ _)]
  have hdiv : n/(m*p)*p = n/m := by
    rw [← Nat.div_div_eq_div_mul,Nat.div_mul_cancel]
    exact (Nat.dvd_div_iff_mul_dvd hm).mpr hd
  unfold mean liftRow density
  rw [← sum_div,← Nat.cast_sum,hcounts, ZMod.card,div_div]
  rw [← hdiv,Nat.cast_mul]

omit [NeZero n] in
lemma lift_primitive (hc : Nat.Coprime m p) (hp : p.Prime) {i j : ZMod m}
    (hij : Nat.Coprime (i.val.gcd j.val) m) {x y : ZMod p} (hxy : x ≠ 0 ∨ y ≠ 0) :
    let f := (ZMod.chineseRemainder hc).symm
    Nat.Coprime ((f (i,x)).val.gcd (f (j,y)).val) (m*p) := by
  intro f
  have hval (a : ZMod m) (b : ZMod p) :
      (f (a,b)).val % m = a.val ∧ (f (a,b)).val % p = b.val := by
    have h := (ZMod.chineseRemainder hc).apply_symm_apply (a,b)
    change ZMod.chineseRemainder hc (f (a,b)) = (a,b) at h
    rw [← ZMod.natCast_zmod_val (f (a,b)),map_natCast] at h
    exact ⟨(ZMod.val_natCast ..).symm.trans (congrArg (fun t => ZMod.val t.1) h),
      (ZMod.val_natCast ..).symm.trans (congrArg (fun t => ZMod.val t.2) h)⟩
  by_contra h
  obtain ⟨r,hr,hr',hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨hrx,hry⟩ := Nat.dvd_gcd_iff.mp hr'
  rcases hr.dvd_mul.mp hd with hm|hp'
  · apply Nat.not_coprime_of_dvd_of_dvd hr.one_lt _ hm hij
    rw [← (hval i x).1,← (hval j y).1]
    exact Nat.dvd_gcd ((Nat.dvd_mod_iff hm).mpr hrx) ((Nat.dvd_mod_iff hm).mpr hry)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hp).mp hp'
  have hx : x.val = 0 := (hval i x).2.symm.trans (Nat.mod_eq_zero_of_dvd hrx)
  have hy : y.val = 0 := (hval j y).2.symm.trans (Nat.mod_eq_zero_of_dvd hry)
  exact hxy.elim (fun h => h (ZMod.val_injective _ (by simpa using hx))) (fun h => h (ZMod.val_injective _ (by simpa using hy)))

lemma prime_step {A : Finset (ZMod n)} (hd : m*p ∣ n) (hc : Nat.Coprime m p)
    (hp : p.Prime) (hQ : 2 ≤ Q) (hs : Sorted p Q) (h : Valid Q A hd)
    {i j : ZMod m} (hij : Nat.Coprime (i.val.gcd j.val) m) :
    Conclusion Q (liftRow A hd hc i) (liftRow A hd hc j) (liftRow A hd hc (i+j)) := by
  have hrow (a : ZMod m) : UnitRow (liftRow A hd hc a) :=
    fun _ => density_unit A hd _
  apply unordered hp hQ hs _ _ _ (hrow _) (hrow _) (hrow _) 0 0
  intro x y hxy
  have h' := h _ _ (lift_primitive hc hp hij hxy)
  unfold liftRow
  rwa [← map_add] at h'

lemma prime_descent {A : Finset (ZMod n)} (hd : m*p ∣ n) (hc : Nat.Coprime m p)
    (hp : p.Prime) (hQ : 2 ≤ Q) (hs : Sorted p Q) (h : Valid Q A hd) (hm : m ∣ n) :
    Valid Q A hm := by
  intro i j hij
  have hh := (prime_step hd hc hp hQ hs h hij).1
  rwa [liftRow_mean A hd hc hm, liftRow_mean A hd hc hm, liftRow_mean A hd hc hm] at hh

end CoprimeThirds.Rank
