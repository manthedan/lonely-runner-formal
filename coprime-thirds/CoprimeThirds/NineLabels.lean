module

public import CoprimeThirds.NinePeriods
public import CoprimeThirds.Multiples

/-! # Determining the two nonzero labels

The radical fibers over one and minus one give actual unit witnesses.
Their translates exclude the zero class modulo nine and both forbidden
doubling relations. This works regardless of the number of prime tests.
-/

@[expose] public section
namespace CoprimeThirds.Rank.Nine
open Finset Kneser

variable {n m : ℕ} [NeZero n] [NeZero m] {A : Finset (ZMod n)}

private lemma witness (hd : m ∣ n) (h3 : 3 ∣ m) (hn : 3 ∣ n)
    (hp : ∀ p ∈ n.primeFactors, p ∣ m) (hf : Free A) (h : Shape A hd h3)
    {i : ZMod m} (hi : i = 1 ∨ i = -1) :
    ∃ x ∈ A, ZMod.castHom hn (ZMod 3) x = ZMod.castHom h3 (ZMod 3) i ∧
      ∀ y ∈ A, x+y ∉ A := by
  have hi' : ZMod.castHom h3 (ZMod 3) i ≠ 0 := by
    rcases hi with rfl|rfl <;> simp only [map_one,map_neg] <;> decide
  have hc := (h i).2 hi'
  have hpos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) (NeZero.pos m)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(fiber A hd i) by omega)
  obtain ⟨hx,hxi⟩ := mem_filter.mp hx
  refine ⟨x,hx,by rw [← down hd h3 hn,hxi],?_⟩
  intro y hy hz
  obtain ⟨p,hp',hg,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hf x hx y hy hz)
  have hpm := hp p (hp'.mem_primeFactors hpn (NeZero.ne n))
  have : Fact p.Prime := ⟨hp'⟩
  have hpx := (Nat.dvd_gcd_iff.mp hg).1
  have hzero : ZMod.castHom hpm (ZMod p) i = 0 := by
    rw [← hxi,← RingHom.comp_apply,ZMod.castHom_comp,ZMod.castHom_apply,
      ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
    exact hpx
  rcases hi with rfl|rfl <;> simp only [map_neg,map_one,neg_eq_zero,one_ne_zero] at hzero

omit [NeZero n] in
private lemma reduce (hd : 9 ∣ n) (hn : 3 ∣ n) (x : ZMod n) :
    ((ZMod.castHom hd (ZMod 9) x).val : ZMod 3) = ZMod.castHom hn (ZMod 3) x := by
  rw [← down hd (by decide) hn]
  conv_rhs => rw [ZMod.castHom_apply,ZMod.cast_eq_val]

lemma classify (hd : m ∣ n) (h3 : 3 ∣ m) (hn : 3 ∣ n) (h9 : 9 ∣ n)
    (hp : ∀ p ∈ n.primeFactors, p ∣ m) (hf : Free A) (h : Shape A hd h3)
    (hs : ∀ i : ZMod 3, i ≠ 0 → 9*#(fiber A hn i) = n) (he : #A = 4*(n/9)) :
    ∃ u : ZMod 9, ¬ 3 ∣ u.val ∧ A = nineSet n u := by
  let f := ZMod.castHom h9 (ZMod 9)
  let g := ZMod.castHom hn (ZMod 3)
  obtain ⟨x,hx,hxi,hx'⟩ := witness hd h3 hn hp hf h (i := 1) (.inl rfl)
  obtain ⟨y,hy,hyi,hy'⟩ := witness hd h3 hn hp hf h (i := -1) (.inr rfl)
  rw [map_one] at hxi
  rw [map_neg,map_one] at hyi
  have row {r : ZMod 3} (hr : r ≠ 0) {z : ZMod n} (hz : z ∈ A) (hzr : g z = r) :
      ∀ t, (t ∈ A ∧ g t = r) ↔ f t = f z := by
    have hper := missing_period hd h3 hn hp hf h hr
    have hcoset := coset h9 (hs r hr) (many_periods hd h3 h hper)
      (x := z) (mem_filter.mpr ⟨hz,hzr⟩)
    intro t
    have hmem := congrArg (fun U => t ∈ U) hcoset
    simpa only [fiber,mem_filter,mem_univ,true_and,eq_iff_iff] using hmem
  have hB := row (by decide : (1 : ZMod 3) ≠ 0) hx hxi
  have hC := row (by decide : (-1 : ZMod 3) ≠ 0) hy hyi
  have hd₁ : f x + f x ≠ f y :=
    fun hh => hx' _ hx ((hC _).mpr ((map_add f x x).trans hh)).1
  have hd₂ : f y + f y ≠ f x :=
    fun hh => hy' _ hy ((hB _).mpr ((map_add f y y).trans hh)).1
  have hfx : ((f x).val : ZMod 3) = 1 := (reduce h9 hn x).trans hxi
  have hfy : ((f y).val : ZMod 3) = -1 := (reduce h9 hn y).trans hyi
  have hneg : f y = -f x := (by decide : ∀ u v : ZMod 9, (u.val : ZMod 3) = 1 →
    (v.val : ZMod 3) = -1 → u+u ≠ v → v+v ≠ u → v = -u) _ _ hfx hfy hd₁ hd₂
  have hu : ¬ 3 ∣ (f x).val := by rw [← ZMod.natCast_eq_zero_iff,hfx]; decide
  refine ⟨f x,hu,eq_of_subset_of_card_le ?_ ((nine_result h9 hu).2.2.trans he.symm).le⟩
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← ZMod.cast_eq_val]
  change f z ∈ ({3,-3,f x,-f x} : Finset (ZMod 9))
  rcases (by decide : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = -1) (g z) with h0|h1|h2
  · have hne : f z ≠ 0 := by
      intro hzero
      exact hx' z hz ((hB _).mpr (by rw [map_add,hzero,add_zero])).1
    have hred : ((f z).val : ZMod 3) = 0 := (reduce h9 hn z).trans h0
    rcases (by decide : ∀ u : ZMod 9, u ≠ 0 → (u.val : ZMod 3) = 0 →
      u = 3 ∨ u = -3) _ hne hred with he'|he' <;> simp [he']
  · simp [(hB z).mp ⟨hz,h1⟩]
  simp [(hC z).mp ⟨hz,h2⟩,hneg]

end CoprimeThirds.Rank.Nine
