module

public import CoprimeThirds.NearKneserCard

/-! # Quantitative Kneser rigidity in three fibers

If three nonempty sets in the indicated fibers contain no solution
and their densities sum to more than five quarters, Kneser forces
the period of the sumset to have index three in the kernel. The two
saturated summands and the complement of their sum can together
occupy at most four labels at the next refinement.
-/

@[expose] public section
namespace CoprimeThirds.Rank.Nine
open Finset Kneser
open scoped Pointwise

variable {n m : ℕ} [NeZero n] [NeZero m] {X Y Z : Finset (ZMod n)} {i j : ZMod m}

theorem near_kneser (ho : Odd n) (hd : 3*m ∣ n) (hm : m ∣ n)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hz : Z.Nonempty)
    (hi : ∀ x ∈ X, ZMod.castHom hm (ZMod m) x = i)
    (hj : ∀ y ∈ Y, ZMod.castHom hm (ZMod m) y = j)
    (hk : ∀ z ∈ Z, ZMod.castHom hm (ZMod m) z = i+j)
    (hdis : Disjoint (X+Y) Z) (hs : 5*(n/m) < 4*(#X + #Y + #Z)) :
    #(labels hd X) + #(labels hd Y) + #(labels hd Z) ≤ 4 := by
  let f := ZMod.castHom hm (ZMod m)
  let T := univ.filter fun x => f x = i+j
  let H := period (X+Y)
  have ht : #T = n/m := card_cast_fiber hm _
  have sub : X+Y ⊆ T := by
    refine add_subset_iff.mpr fun x h y h' => mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [map_add,hi _ h,hj _ h']
  have hu := card_le_card (union_subset sub (show Z ⊆ T from
    fun _ h => mem_filter.mpr ⟨mem_univ _,hk _ h⟩))
  rw [card_union_of_disjoint hdis,ht] at hu
  obtain ⟨a,ha⟩ := add_nonempty.mpr ⟨hx,hy⟩
  have shift (x : ZMod n) (hx : x ∈ H) : a+x ∈ X+Y := mem_period.mp hx _ ha
  have hzero (x : ZMod n) (hx : x ∈ H) : f x = 0 := by
    have he := (mem_filter.mp (sub (shift x hx))).2
    rwa [map_add,(mem_filter.mp (sub ha)).2,add_eq_left] at he
  have hdv : #H ∣ n/m := by
    rw [← ht]
    apply period_dvd
    intro x hx
    refine mem_period.mpr fun b hb => mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [map_add,hzero _ hx,add_zero,(mem_filter.mp hb).2]
  have hsize : #H ≤ #(X+Y) :=
    card_le_card_of_injOn (a+·) shift (add_right_injective a).injOn
  have hkn : #(X+H) + #(Y+H) ≤ #(X+Y) + #H := kneser hx hy
  have hx' : #X ≤ #(X+H) := card_le_card (extend _ (zero_period _))
  have hy' : #Y ≤ #(Y+H) := card_le_card (extend _ (zero_period _))
  have hz' := card_pos.mpr hz
  have hh : 3*#H = n/m := by
    obtain ⟨t,ht'⟩ := hdv
    have ht2 : 1 < t := by
      by_contra! h
      have := Nat.mul_le_mul_left #H h
      rw [mul_one,← ht'] at this
      omega
    have hd' : t ∣ n := (show t ∣ n/m from ⟨#H,ht'.trans (mul_comm ..)⟩).trans
      (Nat.div_dvd_of_dvd hm)
    have ht3 : 3 ≤ t := by
      have := Nat.odd_iff.mp ho
      by_contra! hle
      have heq : t = 2 := by omega
      rw [heq] at hd'
      omega
    have ht4 : t < 4 := by
      by_contra! hle
      have := Nat.mul_le_mul_left #H hle
      omega
    rw [ht',show t = 3 by omega,mul_comm]
  have hperiod : (3*m)*#H = n := by
    rw [mul_comm 3 m,mul_assoc,hh,Nat.mul_div_cancel' hm]
  have hker (z : ZMod n) (hz : z ∈ H) : ZMod.castHom hd (ZMod (3*m)) z = 0 := by
    have he : H = univ.filter fun t => ZMod.castHom hd (ZMod (3*m)) t = 0 :=
      ThirdsSplit.period_cast (D := X+Y) hd hperiod
    rw [he] at hz
    exact (mem_filter.mp hz).2
  have hZ : Z+H ⊆ T \ (X+Y) := by
    refine add_subset_iff.mpr fun z hz x hx => mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,?_⟩,?_⟩
    · rw [map_add,hzero _ hx,add_zero,hk _ hz]
    · intro h
      exact disjoint_left.mp hdis (by simpa using mem_period.mp (period_neg hx) _ h) hz
  have htot := (card_le_card hZ).trans_eq (card_sdiff_of_subset sub)
  have hlt := card_le_card sub
  have hpos : 0 < #H := card_pos.mpr ⟨0,zero_period _⟩
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [add_mul,add_mul]
  have := thick_labels hd X hker
  have := thick_labels hd Y hker
  have := thick_labels hd Z hker
  omega

end CoprimeThirds.Rank.Nine
