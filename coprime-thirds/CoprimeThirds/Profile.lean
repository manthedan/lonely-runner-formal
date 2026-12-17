module

public import CoprimeThirds.DescentBase
public import CoprimeThirds.Kneser

/-! Kneser in the fibers of a cyclic quotient. The period of a sum
between two fibers stabilizes the whole target fiber. -/

@[expose] public section
namespace CoprimeThirds.Rank
open Finset Kneser
open scoped Pointwise

variable {n m : ℕ} [NeZero n] [NeZero m] {A : Finset (ZMod n)} {Q : ℝ}

lemma fiber_sum (hQ : 2 ≤ Q) (hd : m ∣ n) (i j : ZMod m)
    (hi : (fiber A hd i).Nonempty) (hj : (fiber A hd j).Nonempty)
    (hk : (fiber A hd (i+j)).Nonempty)
    (hdis : Disjoint (fiber A hd i + fiber A hd j) (fiber A hd (i+j)))
    (hr : ∀ t : ℕ, 1 < t → t ∣ n/m → Q ≤ 2*t) :
    Q * ((#(fiber A hd i) : ℝ) + #(fiber A hd j) + #(fiber A hd (i+j))) ≤
      (Q+2) * (↑(n/m : ℕ) : ℝ) := by
  let X := fiber A hd i
  let Y := fiber A hd j
  let Z := fiber A hd (i+j)
  let f := ZMod.castHom hd (ZMod m)
  let T := univ.filter (fun x : ZMod n => f x = i+j)
  let H := period (X+Y)
  have ht : #T = n/m := card_cast_fiber hd _
  have sub : X+Y ⊆ T := by
    refine add_subset_iff.mpr fun x hx y hy => mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [map_add,(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  have hu := card_le_card (union_subset sub (show Z ⊆ T from
    fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩))
  rw [card_union_of_disjoint hdis,ht] at hu
  change #(X+Y) + #Z ≤ n/m at hu
  obtain ⟨a,ha⟩ := add_nonempty.mpr (show X.Nonempty ∧ Y.Nonempty from ⟨hi,hj⟩)
  have shift (x : ZMod n) (hx : x ∈ H) : a+x ∈ X+Y := mem_period.mp hx _ ha
  have hdv : #H ∣ n/m := by
    rw [← ht]
    apply period_dvd
    intro x hx
    have hf := (mem_filter.mp (sub (shift x hx))).2
    rw [map_add,(mem_filter.mp (sub ha)).2,add_eq_left] at hf
    refine mem_period.mpr fun b hb => mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [map_add,hf,add_zero,(mem_filter.mp hb).2]
  have hsize : #H ≤ #(X+Y) :=
    card_le_card_of_injOn (a+·) shift (add_right_injective a).injOn
  obtain ⟨t,he⟩ := hdv
  have hz : 0 < #Z := card_pos.mpr hk
  have ht' : 1 < t := by
    by_contra! h
    have := Nat.mul_le_mul_left #H h
    rw [mul_one,← he] at this
    omega
  have hp := hr t ht' ⟨#H,he.trans (mul_comm ..)⟩
  have hmul : Q * #H ≤ 2 * (↑(n/m : ℕ) : ℝ) := by
    rw [he,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) #H)]
  have hh : #X + #Y ≤ #(X+Y) + #H :=
    (Nat.add_le_add (card_le_card (extend X (zero_period (X+Y))))
      (card_le_card (extend Y (zero_period (X+Y))))).trans (kneser hi hj)
  have hnat : #X + #Y + #Z ≤ n/m + #H := by omega
  have hh' : (#X : ℝ) + #Y + #Z ≤ (↑(n/m : ℕ) : ℝ) + #H := by exact_mod_cast hnat
  change Q * ((#X : ℝ) + #Y + #Z) ≤ _
  linarith only [hmul,mul_le_mul_of_nonneg_left hh' (by linarith : 0 ≤ Q)]

omit [NeZero m] in
lemma fiber_disjoint (hd : m ∣ n) (hp : ∀ p ∈ n.primeFactors, p ∣ m)
    (hf : Free A) (i j : ZMod m) (hc : Nat.Coprime (i.val.gcd j.val) m) :
    Disjoint (fiber A hd i + fiber A hd j) (fiber A hd (i+j)) := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨p,hp',hg,hn⟩ := Nat.Prime.not_coprime_iff_dvd.mp
      (hf x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (mem_filter.mp h).1)
    have hm := hp p (hp'.mem_primeFactors hn (NeZero.ne n))
    have hit {r : ZMod m} {x : ZMod n} (hxr : x ∈ fiber A hd r) (hpx : p ∣ x.val) :
        p ∣ r.val := by
      rw [← (mem_filter.mp hxr).2,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast,
        Nat.dvd_mod_iff hm]
      exact hpx
    obtain ⟨hpx,hpy⟩ := Nat.dvd_gcd_iff.mp hg
    exact Nat.not_coprime_of_dvd_of_dvd hp'.one_lt
      (Nat.dvd_gcd (hit hx hpx) (hit hy hpy)) hm hc

lemma profile_valid (hQ : 2 ≤ Q) (hd : m ∣ n)
    (hp : ∀ p ∈ n.primeFactors, p ∣ m)
    (hr : ∀ t : ℕ, 1 < t → t ∣ n/m → Q ≤ 2*t)
    (hf : Free A) : Valid Q A hd := by
  intro i j hc
  have hdis := fiber_disjoint hd hp hf i j hc
  have hu (r : ZMod m) := (range_L hQ (density_unit A hd r)).2
  have empty (r : ZMod m) (h : fiber A hd r = ∅) : L Q (density A hd r) ≤ -1 := by
    exact (min_le_left ..).trans (by simp [density,h])
  rcases (fiber A hd i).eq_empty_or_nonempty with hi|hi
  · linarith only [empty i hi,hu j,hu (i+j)]
  rcases (fiber A hd j).eq_empty_or_nonempty with hj|hj
  · linarith only [hu i,empty j hj,hu (i+j)]
  rcases (fiber A hd (i+j)).eq_empty_or_nonempty with hk|hk
  · linarith only [hu i,hu j,empty _ hk]
  have h := fiber_sum hQ hd i j hi hj hk hdis hr
  refine le_trans (add_le_add (add_le_add (min_le_right ..) (min_le_right ..))
    (min_le_right ..)) ?_
  rw [← add_div,← add_div,div_le_iff₀ (by linarith : 0 < Q-1)]
  unfold density
  have hpos := divisor_pos hd
  field_simp
  linarith only [h]

end CoprimeThirds.Rank
