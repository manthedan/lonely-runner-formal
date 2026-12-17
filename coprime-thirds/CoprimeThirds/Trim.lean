module

public import CoprimeThirds.DescentCRT
public import CoprimeThirds.NearKneserDefs
public import CoprimeThirds.LocalRemoval
public import CoprimeThirds.UniformLoads

/-! Uniform local removal beyond the prime cutoff. -/

@[expose] public section
namespace CoprimeThirds.Rank.Nine
open Finset Removal

variable {n m : ℕ} [NeZero n] [NeZero m] {A : Finset (ZMod n)}

def hit (A : Finset (ZMod n)) (hd : m ∣ n) (i : ZMod m) (p : ℕ) :=
  (fiber A hd i).filter fun x => p ∣ x.val

lemma hit_size (hd : m ∣ n) (i : ZMod m) {p : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hpm : ¬ p ∣ m) :
    (#(hit A hd i p) : ℝ) ≤ weight p * (↑(n/m : ℕ) : ℝ) := by
  have hc := (hp.coprime_iff_not_dvd.mpr hpm).symm
  have hd' := hc.mul_dvd_of_dvd_of_dvd hd hpn
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcap : #(hit A hd i p) ≤ n/(m*p) := by
    rw [← card_cast_fiber hd' ((ZMod.chineseRemainder hc).symm (i,0))]
    apply card_le_card
    intro x hx
    obtain ⟨hx,hpx⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← (ZMod.chineseRemainder hc).injective.eq_iff, RingEquiv.apply_symm_apply,
      project hd' hd hpn hc,(mem_filter.mp hx).2,Prod.mk.injEq]
    exact ⟨rfl,by rwa [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]⟩
  rw [← Nat.div_div_eq_div_mul] at hcap
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_large hp.pos) (by positivity))
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)]
  exact_mod_cast (Nat.le_div_iff_mul_le hp.pos).mp hcap

theorem trim_cutoff (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ (n m : ℕ) [NeZero n] [NeZero m] (hd : m ∣ n),
      (∀ p ∈ n.primeFactors, p ≤ B → p ∣ m) →
      ∀ A : Finset (ZMod n), Free A → Trimmed A hd ε := by
  obtain ⟨δ,hδ,hr⟩ := local_removal ε he
  obtain ⟨B,hB⟩ := tail_bound δ hδ
  refine ⟨B,?_⟩
  intro n m _ _ hd hm A hf i j hij
  apply hr n m hd A i j
  let P := (Primes n).filter fun p => B < p ∧ ¬ p ∣ m
  let D := fun p => hit A hd i p ×ˢ hit A hd j p
  let X := fiber A hd i
  let Y := fiber A hd j
  let Z := fiber A hd (i+j)
  have hsub : (X ×ˢ Y).filter (fun t => t.1+t.2 ∈ Z) ⊆ P.biUnion D := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,hz⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨p,hp,hg,hn⟩ := Nat.Prime.not_coprime_iff_dvd.mp
      (hf _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 (mem_filter.mp hz).1)
    obtain ⟨hpx,hpy⟩ := Nat.dvd_gcd_iff.mp hg
    have hp' := hp.mem_primeFactors hn (NeZero.ne n)
    have hpm : ¬p ∣ m := by
      intro hdv
      apply Nat.not_coprime_of_dvd_of_dvd hp.one_lt _ hdv hij
      rw [← (mem_filter.mp hx).2,← (mem_filter.mp hy).2,ZMod.castHom_apply,ZMod.cast_eq_val,
        ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast,ZMod.val_natCast,Nat.dvd_gcd_iff,
        Nat.dvd_mod_iff hdv,Nat.dvd_mod_iff hdv]
      exact ⟨hpx,hpy⟩
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp',lt_of_not_ge (mt (hm p hp') hpm),hpm⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hx,hpx⟩,mem_filter.mpr ⟨hy,hpy⟩⟩⟩
  have hs : ∑ p ∈ P, weight p ^ 2 ≤ δ := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)) (hB n)
    exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity))
  rw [Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp,_,hpm⟩ := mem_filter.mp hp
  obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hp
  unfold D
  rw [card_product,Nat.cast_mul,← mul_pow,sq]
  exact mul_le_mul (hit_size hd i hpr hpn hpm) (hit_size hd j hpr hpn hpm)
    (by positivity) (mul_nonneg (weight_nonneg _) (by positivity))

end CoprimeThirds.Rank.Nine
