module

public import EvenCubes.Population

/-! # Conditional proportions after the two residue tests -/

@[expose] public section
namespace EvenCubes.Screen
open Finset Marking

variable {M b : ℕ} [NeZero M]

theorem initial_five (h5 : ¬ 5 ∣ M) : 2*M ≤ 3*#(initial M) := by
  have hd := Nat.gcd_dvd_left M 15
  have hc : (M.gcd 15).Coprime 5 :=
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr fun h => h5 (h.trans hd)).symm
  have h3 : M.gcd 15 ∣ 3 :=
    hc.dvd_of_dvd_mul_left (show M.gcd 15 ∣ 5 * 3 from Nat.gcd_dvd_right M 15)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3 with he | he
  · simp [initial,he,ZMod.card]
    omega
  · rw [he] at hd
    let V : Finset (ZMod 3) := univ.erase 0
    have hi : initial M = lift V := by
      ext i
      unfold V
      rw [initial, mem_filter, and_iff_right (mem_univ _), he, mem_lift,
        mem_erase, and_iff_left (mem_univ _), ZMod.cast_eq_val,
        (show Nat.Prime 3 by decide).coprime_iff_not_dvd, ne_eq, ZMod.natCast_eq_zero_iff]
    have h := periodic_count (F := (univ : Finset (ZMod M))) (d := 1)
      (by intro i j; simp) hd (by simp) V
    rw [univ_inter, ← hi, card_univ, ZMod.card, show #V = 2 by simp [V,ZMod.card]] at h
    exact h.ge

theorem initial_periodic : Periodic (initial M) (M.gcd 15) := by
  classical
  let d := M.gcd 15
  have : NeZero d := ⟨(Nat.gcd_pos_of_pos_left 15 (NeZero.pos M)).ne'⟩
  let V := univ.filter fun i : ZMod d => IsUnit i
  have hd : d ∣ M := Nat.gcd_dvd_left ..
  have he : initial M = lift V := by
    ext i
    simp only [initial,mem_filter,mem_univ,true_and,mem_lift,V]
    rw [Nat.coprime_comm, ← ZMod.isUnit_iff_coprime, ZMod.natCast_val]
  rw [he]
  exact periodic_lift hd _

theorem allowed_rate {X : Finset (ZMod M)} (he : X ⊆ eligibleClasses M)
    (hx : NearbyTests X) (hc : M.Coprime (2*b)) :
    (#(eligibleClasses M \ X)ᶜ : ℝ) ≤ rate b * M := by
  have hs := he.trans eligibleClasses_subset_initial
  have h := hx.bound hs initial_periodic (fun _ hy => (mem_filter.mp (hs hy)).2)
  have h1 := eligibleClasses_density (M:=M)
  have h2 := initial_bound (M:=M)
  have h3 := card_le_univ (eligibleClasses M)
  rw [ZMod.card] at h3
  have h4 := card_le_card he
  rw [card_compl,ZMod.card,card_sdiff_of_subset he]
  unfold rate
  split_ifs with hb
  · have h5 := initial_five (M:=M) (fun h5 =>
      (show ¬(5:ℕ) = 1 by decide) (Nat.eq_one_of_dvd_coprimes hc h5 (dvd_mul_of_dvd_right hb _)))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    exact_mod_cast (show (M - (#(eligibleClasses M) - #X))*100 ≤ 56*M by omega)
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    exact_mod_cast (show (M - (#(eligibleClasses M) - #X))*100 ≤ 65*M by omega)

end EvenCubes.Screen
