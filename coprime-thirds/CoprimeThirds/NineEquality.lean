module

public import CoprimeThirds.NineLabels

/-! # Classification of all maximizers in the row divisible by nine

No symmetry is assumed. The rank input is needed only at the other
prime divisors of the actual order.
-/

@[expose] public section
namespace CoprimeThirds.Rank
open Finset

variable {n : ℕ} [NeZero n] {A : Finset (ZMod n)}

theorem nine_equality (ho : Odd n) (hd : 9 ∣ n) (h5 : ¬5 ∣ n)
    (hs : ∀ p ∈ n.primeFactors.erase 3, Sorted p 6) (hf : Free A)
    (he : #A = bound n) : Listed A := by
  have h2 : ¬2 ∣ n := by have := Nat.odd_iff.mp ho; omega
  have h15 : ¬15 ∣ n := by omega
  have hn : 3 ∣ n := by omega
  rw [bound,ite_eq_right h2,ite_eq_right h15,ite_eq_left hd] at he
  rw [Listed,ite_eq_right h2,ite_eq_right h15,ite_eq_left hd]
  have heq : 9*#A = 4*n := by omega
  have heq' : 3*(#A : ℝ) = (1+2/6)*n := by
    have hh : 9*(#A : ℝ) = 4*n := by exact_mod_cast heq
    linarith
  let m := ∏ p ∈ n.primeFactors, p
  have hm : m ∣ n := Nat.prod_primeFactors_dvd _
  have : NeZero m := ⟨(Nat.pos_of_dvd_of_pos hm (NeZero.pos n)).ne'⟩
  have hp (p : ℕ) (hh : p ∈ n.primeFactors) : p ∣ m := dvd_prod_of_mem _ hh
  have h3 := hp 3 (Nat.prime_three.mem_primeFactors hn (NeZero.ne n))
  have hQ : (2:ℝ) ≤ 6 := by norm_num
  have hv : Valid 6 A hm := by
    refine profile_valid hQ hm hp ?_ hf
    intro t ht h
    have htn := h.trans (Nat.div_dvd_of_dvd hm)
    have ht' : 3 ≤ t := by
      by_contra! hle
      have ht2 : t = 2 := by omega
      exact h2 (ht2 ▸ htn)
    exact_mod_cast (show 6 ≤ 2*t by omega)
  have hv3 := retain hn Nat.prime_three.squarefree hQ (A := A)
    (fun p hp hh => hs p (mem_erase.mpr ⟨by rintro rfl; exact hh dvd_rfl,hp⟩)) hv
  obtain ⟨d,hmd⟩ := h3
  have hd' : 3*d ∣ n := hmd ▸ hm
  have hsq : Squarefree (3*d) := hmd ▸ (show Squarefree m from Nat.squarefree_prod_primeFactors _)
  have hlarge (p : ℕ) (hpr : p.Prime) (hpd : p ∣ d) : (6:ℝ) < p := by
    have hpn := hpd.trans ((dvd_mul_left d 3).trans hd')
    have hp2 : p ≠ 2 := by rintro rfl; contradiction
    have hp5 : p ≠ 5 := by rintro rfl; contradiction
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact Nat.not_coprime_of_dvd_of_dvd hpr.one_lt dvd_rfl hpd
        (Nat.coprime_of_squarefree_mul hsq)
    have := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)
    have := hpr.two_le
    exact_mod_cast (show 6 < p by omega)
  have : NeZero (3*d) := ⟨hsq.ne_zero⟩
  have hp' (p : ℕ) (hh : p ∈ n.primeFactors) : p ∣ 3*d := hmd ▸ hp p hh
  have hc := (equality_profile hn hQ hs hv heq' hd' hsq hlarge).2
  obtain ⟨hshape,hsize⟩ := Nine.profile ho hd' (dvd_mul_right 3 d) hn hp' hf hv3 heq hc
  exact Nine.classify hd' (dvd_mul_right 3 d) hn hd hp' hf hshape hsize he

end CoprimeThirds.Rank
