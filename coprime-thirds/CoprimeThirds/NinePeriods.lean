module

public import CoprimeThirds.NineProfile
public import CoprimeThirds.WaveThirdsPeriod

/-! # A common period from the missing part of the fiber at three

For each occupied label y outside the zero row, the possible differences
z-y with z in the output fiber exhaust the entire missing part at three.
Consequently each missing element stabilizes both nonzero rows. Their
translates through the quotient supply enough periods for a full coset.
-/

@[expose] public section
namespace CoprimeThirds.Rank.Nine
open Finset Kneser
open scoped Pointwise

variable {n m : ℕ} [NeZero n] [NeZero m] {A : Finset (ZMod n)}

def missing (A : Finset (ZMod n)) (hd : m ∣ n) :=
  (univ.filter fun x => ZMod.castHom hd (ZMod m) x = 3) \ A

omit [NeZero n] [NeZero m] in
lemma down (hd : m ∣ n) (h3 : 3 ∣ m) (hn : 3 ∣ n) (x : ZMod n) :
    ZMod.castHom h3 (ZMod 3) (ZMod.castHom hd (ZMod m) x) = ZMod.castHom hn (ZMod 3) x := by
  rw [← RingHom.comp_apply,ZMod.castHom_comp]

omit [NeZero n] [NeZero m] in
lemma three_zero (h3 : 3 ∣ m) : ZMod.castHom h3 (ZMod 3) 3 = 0 := by
  rw [map_ofNat]; decide

lemma missing_count (hd : m ∣ n) (h3 : 3 ∣ m) (h : Shape A hd h3) :
    3 * #(missing A hd) = n/m := by
  let T := univ.filter fun x => ZMod.castHom hd (ZMod m) x = 3
  have hcap : #T = n/m := card_cast_fiber hd 3
  have hT : T ∩ A = fiber A hd 3 := by ext x; simp only [fiber,T,mem_inter,mem_filter,mem_univ,true_and,and_comm]
  have hm := card_sdiff_add_card_inter T A
  rw [hT,hcap] at hm
  have := (h 3).1 (three_zero h3)
  change 3 * #(T \ A) = n/m
  omega

private lemma primitive (h3 : 3 ∣ m) {i : ZMod m} (hi : ZMod.castHom h3 (ZMod 3) i ≠ 0) :
    Nat.Coprime ((3 : ZMod m).val.gcd i.val) m := by
  by_contra h
  obtain ⟨p,hp,hp',hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hp'
  rw [show (3 : ZMod m) = ((3:ℕ) : ZMod m) by norm_num,
    ZMod.val_natCast,Nat.dvd_mod_iff hm] at h₁
  have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h₁
  apply hi
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
  exact he ▸ h₂

lemma missing_period (hd : m ∣ n) (h3 : 3 ∣ m) (hn : 3 ∣ n)
    (hp : ∀ p ∈ n.primeFactors, p ∣ m) (hf : Free A) (h : Shape A hd h3)
    {r : ZMod 3} (hr : r ≠ 0) :
    missing A hd ⊆ period (fiber A hn r) := by
  intro x hx
  refine mem_period.mpr fun y hy => ?_
  let i := ZMod.castHom hd (ZMod m) y
  have hi : ZMod.castHom h3 (ZMod 3) i ≠ 0 := by
    unfold i
    rw [down hd h3 hn,(mem_filter.mp hy).2]
    exact hr
  have hj : ZMod.castHom h3 (ZMod 3) (3+i) ≠ 0 := by rw [map_add,three_zero h3,zero_add]; exact hi
  have hdis := fiber_disjoint hd hp hf 3 i (primitive h3 hi)
  let Z := fiber A hd (3+i)
  have he : Z.image (· - y) = missing A hd := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
      have hu' : ZMod.castHom hd (ZMod m) (z-y) = 3 := by
        rw [map_sub,(mem_filter.mp hz).2]
        exact add_sub_cancel_right _ _
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu'⟩,fun h' => ?_⟩
      exact disjoint_left.mp hdis (mem_add.mpr ⟨z-y,mem_filter.mpr ⟨h',hu'⟩,y,
        mem_filter.mpr ⟨(mem_filter.mp hy).1,rfl⟩,sub_add_cancel ..⟩) hz
    rw [card_image_of_injective _ sub_left_injective]
    have hZ : 3 * #Z = n/m := (h (3+i)).2 hj
    have := missing_count hd h3 h
    omega
  obtain ⟨z,hz,heq⟩ := mem_image.mp (he.symm ▸ hx : x ∈ Z.image (· - y))
  change z-y = x at heq
  rw [← heq,add_sub_cancel]
  refine mem_filter.mpr ⟨(mem_filter.mp hz).1,?_⟩
  rw [← down hd h3 hn,(mem_filter.mp hz).2,map_add,three_zero h3,zero_add]
  exact (down hd h3 hn y).trans (mem_filter.mp hy).2

private lemma multiples_period {D : Finset (ZMod n)} {x : ZMod n}
    (hx : x ∈ period D) (k : ℕ) : k • x ∈ period D := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul]; exact period_add ih hx

lemma many_periods (hd : m ∣ n) (h3 : 3 ∣ m) (h : Shape A hd h3)
    {D : Finset (ZMod n)} (hs : missing A hd ⊆ period D) :
    n ≤ 9 * #(period D) := by
  let F := missing A hd
  have hF : 3 * #F = n/m := missing_count hd h3 h
  have hpos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) (NeZero.pos m)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #F by omega)
  let f : ℕ × ZMod n → ZMod n := fun t => t.1 • x + t.2
  have hcast (y : ZMod n) (hy : y ∈ F) : ZMod.castHom hd (ZMod m) y = 3 :=
    (mem_filter.mp (mem_sdiff.mp hy).1).2
  have hcount : #(range (m/3) ×ˢ F) ≤ #(period D) := by
    apply card_le_card_of_injOn f
    · rintro ⟨k,y⟩ hy
      exact period_add (multiples_period (hs hx) k) (hs (mem_product.mp hy).2)
    rintro ⟨k,y⟩ hy ⟨l,z⟩ hz he
    obtain ⟨hk,hy⟩ := mem_product.mp hy
    obtain ⟨hl,hz⟩ := mem_product.mp hz
    have hk' : k*3 < m := by have := mem_range.mp hk; omega
    have hl' : l*3 < m := by have := mem_range.mp hl; omega
    have he' := congrArg (ZMod.castHom hd (ZMod m)) he
    change k • x + y = l • x + z at he
    change ZMod.castHom hd (ZMod m) (k • x + y) = ZMod.castHom hd (ZMod m) (l • x + z) at he'
    rw [map_add,map_add,map_nsmul,map_nsmul,hcast _ hx,hcast _ hy,hcast _ hz,
      add_left_inj,nsmul_eq_mul,nsmul_eq_mul] at he'
    have heq : ((k*3 : ℕ) : ZMod m) = ((l*3 : ℕ) : ZMod m) := by push_cast; exact he'
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hk',ZMod.val_natCast_of_lt hl'] at hval
    have hkl : k = l := by omega
    subst l
    exact Prod.ext rfl (add_left_cancel he)
  rw [card_product,card_range] at hcount
  calc
    n = m * (n/m) := (Nat.mul_div_cancel' hd).symm
    _ = (3*(m/3)) * (3*#F) := by rw [Nat.mul_div_cancel' h3,hF]
    _ = 9*((m/3)*#F) := by ring
    _ ≤ 9*#(period D) := Nat.mul_le_mul_left _ hcount

lemma coset (h9 : 9 ∣ n) {D : Finset (ZMod n)} (hc : 9*#D = n)
    (hp : n ≤ 9*#(period D)) {x : ZMod n} (hx : x ∈ D) :
    D = univ.filter fun y => ZMod.castHom h9 (ZMod 9) y = ZMod.castHom h9 (ZMod 9) x := by
  have hle : #(period D) ≤ #D := by
    rw [← card_singleton_add x (period D)]
    refine card_le_card fun y hy => ?_
    simpa using mem_period.mp (in_coset.mp hy) x hx
  have he := ThirdsSplit.period_cast (D := D) h9 (by omega)
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [card_cast_fiber]; omega)
  intro y hy
  have hsub : y-x ∈ period D := by
    rw [he]
    exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub,(mem_filter.mp hy).2,sub_self]⟩
  simpa using mem_period.mp hsub x hx

end CoprimeThirds.Rank.Nine
