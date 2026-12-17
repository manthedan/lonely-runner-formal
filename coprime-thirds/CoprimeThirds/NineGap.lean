module

public import CoprimeThirds.ProfileGap
public import CoprimeThirds.High
public import CoprimeThirds.NearKneserRounding
public import CoprimeThirds.Trim
public import CoprimeThirds.CompactTransfer

/-! Choose the tail cutoff first. Compactness is applied only to the
finitely many squarefree profiles below the resulting bound. -/

@[expose] public section
namespace CoprimeThirds.Rank.Nine
open Finset

variable {n m : ℕ} [NeZero n] [NeZero m] {A : Finset (ZMod n)}

lemma valid_six (ho : Odd n) (h5 : ¬5 ∣ n) (hm : m ∣ n) (h3 : 3 ∣ m)
    (hsq : Squarefree m) (hf : Free A) : Valid 6 A hm := by
  let r := ∏ p ∈ n.primeFactors, p
  have hr : r ∣ n := Nat.prod_primeFactors_dvd _
  have : NeZero r := ⟨(Nat.pos_of_dvd_of_pos hr (NeZero.pos n)).ne'⟩
  have hQ : (2:ℝ) ≤ 6 := by norm_num
  refine retain hm hsq hQ (fun p hp hn => sorted_six ho h5 p
    (mem_erase.mpr ⟨by rintro rfl; contradiction,hp⟩)) ?_
  refine profile_valid hQ hr (fun p hp => dvd_prod_of_mem _ hp) ?_ hf
  intro t ht hd
  have := Nat.odd_iff.mp (ho.of_dvd_nat (hd.trans (Nat.div_dvd_of_dvd hr)))
  exact_mod_cast (show 6 ≤ 2*t by omega)

lemma cutoff (n B : ℕ) [NeZero n] (h9 : 9 ∣ n) :
    ∃ m : ℕ, m ≤ ∏ i ∈ Icc 1 (max 3 B), i ∧ 3 ∣ m ∧ Squarefree m ∧ 3*m ∣ n ∧
      ∀ p ∈ n.primeFactors, p ≤ B → p ∣ m := by
  let P := n.primeFactors.filter (· ≤ max 3 B)
  let m := ∏ p ∈ P, p
  have hh (p : ℕ) (hp : p ∈ P) := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hsq : Squarefree m := by
    have hm := Nat.primeFactors_prod hh
    exact (Nat.squarefree_prod_primeFactors m) |> fun h => by rwa [hm] at h
  have hm : m ∣ n := (prod_dvd_prod_of_subset _ _ _ (filter_subset ..)).trans
    (Nat.prod_primeFactors_dvd n)
  have h3 : 3 ∣ m := dvd_prod_of_mem _ (mem_filter.mpr
    ⟨Nat.prime_three.mem_primeFactors (by omega) (NeZero.ne n),le_max_left ..⟩)
  have hle : m ≤ ∏ i ∈ Icc 1 (max 3 B), i := by
    apply Nat.le_of_dvd
    · exact prod_pos fun i hi => (mem_Icc.mp hi).1
    apply prod_dvd_prod_of_subset
    exact fun p hp => mem_Icc.mpr ⟨(hh p hp).pos,(mem_filter.mp hp).2⟩
  refine ⟨m,hle,h3,hsq,?_,fun p hp hb => dvd_prod_of_mem _
    (mem_filter.mpr ⟨hp,hb.trans (le_max_right ..)⟩)⟩
  obtain ⟨d,hmd⟩ := h3
  rw [hmd] at hsq hm ⊢
  rw [← mul_assoc]
  exact (Nat.coprime_of_squarefree_mul hsq).pow_left 2 |>.mul_dvd_of_dvd_of_dvd h9
    ((dvd_mul_left _ _).trans hm)

lemma near_good {ρ : ℝ} (h9 : 9 ∣ n) (h5 : ¬ 5 ∣ n) (ho : Odd n)
    (hm : m ∣ n) (ha : (bound n : ℝ) ≤ #A + ρ * n) :
    4/9*(m:ℝ) ≤ (∑ i, density A hm i) + ρ*m := by
  have h2 : ¬2 ∣ n := by have := Nat.odd_iff.mp ho; omega
  have h15 : ¬15 ∣ n := by omega
  have hh : 9*(bound n : ℝ) = 4*n := by
    exact_mod_cast (show 9*bound n = 4*n by
      rw [bound,ite_eq_right h2,ite_eq_right h15,ite_eq_left h9]; omega)
  have he : (m:ℝ) * (↑(n/m : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hm
  rw [density_total]
  apply le_of_mul_le_mul_right _ (divisor_pos hm)
  rw [add_mul,div_mul_cancel₀ _ (divisor_pos hm).ne',mul_assoc,he,mul_assoc,he]
  linarith

end CoprimeThirds.Rank.Nine
