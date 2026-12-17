module

public import EvenCubes.LocalBound

/-! # Good and bad classes for a reflected interval

Testing primitivity at the primes of gcd(g,n) makes translation by n
invisible to the test. Thus classes lost in either direction are charged
only to primes of g which do not divide n. -/

@[expose] public section
namespace EvenCubes.UpperHalf
open Finset

abbrev project (g n : ℕ) := ZMod.castHom (Nat.gcd_dvd_left g n) (ZMod (g.gcd n))

noncomputable def units (g n : ℕ) [NeZero g] : Finset (ZMod g) := by
  classical
  exact univ.filter fun i => IsUnit (project g n i)

noncomputable def loss (g n : ℕ) : ℝ :=
  ∑ p ∈ g.primeFactors \ (g.gcd n).primeFactors, 1 / (p : ℝ)

noncomputable def cap (g : ℕ) : ℝ := if 5 ∣ g then 2/5 else 4/11

variable {g n : ℕ} [NeZero g] {V S : Finset (ZMod g)} {f : ZMod g → ℝ}

@[simp] theorem mem_units {i : ZMod g} :
    i ∈ units g n ↔ IsUnit (project g n i) := by
  classical
  rw [units,mem_filter,and_iff_right (mem_univ _)]

theorem mem_iff (i : ZMod g) :
    i ∈ units g n ↔ ∀ p ∈ (g.gcd n).primeFactors, ¬p ∣ i.val := by
  rw [mem_units,project,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.isUnit_iff_coprime]
  constructor
  · intro h p hp hd
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd hp' h
  · intro h
    by_contra hc
    obtain ⟨p,hp,hd,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact h p (Nat.mem_primeFactors.mpr
      ⟨hp,hpd,(Nat.gcd_pos_of_pos_left n (NeZero.pos g)).ne'⟩) hd

theorem support_bound (hg : Odd g) (h3 : ¬3 ∣ g)
    (P : Projected (project g n) S f) (hm : (g : ℝ)/3 < ∑ i, f i) :
    (#((units g n).filter fun i => 0 < f i) : ℝ) ≤ cap g * g := by
  let W := (units g n).filter fun i => 0 < f i
  have hs : W ⊆ S := fun i h => P.support i (mem_filter.mp h).2
  have h := P.free hg hm hs (fun _ h => mem_units.mp (mem_filter.mp h).1)
  change (#W : ℝ) ≤ cap g * g
  unfold cap
  split
  · have hc : (5 : ℝ) * #W ≤ 2 * g := by exact_mod_cast sum_free_two_fifths hg h
    linarith
  · rename_i h5
    have hc : g.Coprime 30 :=
      (Nat.coprime_two_right.mpr hg).mul_right
        ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.mul_right
          (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm)
    have hb : (11 : ℝ) * #W ≤ 4 * g := by exact_mod_cast sum_free_four_elevenths hc h
    linarith

theorem bad_bound {c : ZMod g} (hc : c = 0 ∨ c = (n : ZMod g)) (hv : V ⊆ units g n)
    [DecidablePred (fun i : ZMod g => ¬ IsUnit (i-c))] :
    (#(V.filter fun i => ¬ IsUnit (i-c)) : ℝ) ≤ loss g n * g := by
  have hz : project g n c = 0 := by
    rcases hc with rfl | rfl
    · exact map_zero _
    · rw [map_natCast,ZMod.natCast_eq_zero_iff]
      exact Nat.gcd_dvd_right ..
  let T := g.primeFactors \ (g.gcd n).primeFactors
  let B (p : ℕ) := (range g).filter fun x => p ∣ x
  have hs : #(V.filter fun i => ¬ IsUnit (i-c)) ≤ #(T.biUnion B) := by
    refine card_le_card_of_injOn (fun i : ZMod g => (i-c).val) ?_ ?_
    · intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      have hu : i-c ∈ units g n := by
        rw [mem_units,map_sub,hz,sub_zero]
        exact mem_units.mp (hv hi)
      have hcop : ¬(i-c).val.Coprime g := by
        rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
        exact h
      obtain ⟨p,hp,hd,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
      refine mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp.mem_primeFactors' hg,?_⟩,
        mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),hd⟩⟩
      exact fun hm => (mem_iff _ |>.mp hu) _ hm hd
    · exact fun _ _ _ _ h => sub_left_inj.mp (ZMod.val_injective g h)
  apply le_trans (Nat.cast_le.mpr (hs.trans card_biUnion_le))
  rw [Nat.cast_sum,loss,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro p hp
  have hp' := (mem_sdiff.mp hp).1
  have he := congrArg (Rat.cast : ℚ → ℝ) (sieve g p ∅ ∅ (Nat.dvd_of_mem_primeFactors hp')
    (Nat.pos_of_mem_primeFactors hp') (by simp))
  simpa [B,mul_comm,one_div,div_eq_mul_inv] using he

end EvenCubes.UpperHalf
