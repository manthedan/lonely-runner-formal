module

public import IntervalCubes.Rows

/-! A translation with one exiting point must generate the whole group. -/

@[expose] public section
open Finset
open scoped Pointwise
namespace IntervalCubes.Kneser

variable {d : ℕ} [NeZero d] {S : Finset (ZMod d)} {t : ZMod d}

private def orbit (t : ZMod d) : Finset (ZMod d) :=
  univ.image (fun z => z*t)

private lemma period_orbit (t x : ZMod d) : x ∈ period (orbit t) ↔ ∃ z, z*t = x := by
  constructor
  · intro hx
    have hz : (0 : ZMod d) ∈ orbit t := mem_image.mpr ⟨0,mem_univ _,zero_mul _⟩
    simpa [orbit] using mem_period.mp hx _ hz
  · rintro ⟨z,rfl⟩
    refine mem_period.mpr fun a ha => ?_
    obtain ⟨w, -, rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨w+z,mem_univ _,add_mul ..⟩

private lemma exit_point {a : ZMod d} (ha : PartialRow S (orbit t) a) :
    ∃ x ∈ (S + {t}) \ S, x-a ∈ period (orbit t) := by
  obtain ⟨ha, y, hy, hn⟩ := ha
  obtain ⟨z, rfl⟩ := (period_orbit t y).mp hy
  by_contra! h
  have hh (n : ℕ) : a + n*t ∈ S := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      by_contra hc
      refine h _ (mem_sdiff.mpr ⟨mem_add.mpr ⟨_, ih, t, mem_singleton_self _, ?_⟩, hc⟩)
        ((period_orbit t _).mpr ⟨↑(n+1), ?_⟩)
      · rw [Nat.cast_succ, add_mul, one_mul, add_assoc]
      · simp
  exact hn (by simpa using hh z.val)

lemma step_generates (h : Critical S) (ht : t ≠ 0)
    (hs : #(S ∪ (S + {t})) ≤ #S + 1) : ∃ u, u*t = 1 := by
  by_contra hn
  have hm : (1 : ZMod d) ∉ period (orbit t) := mt (period_orbit _ _).mp hn
  have hlt : #(period (orbit t)) < Fintype.card (ZMod d) := by
    by_contra! hge
    rw [eq_univ_of_card _ (le_antisymm (card_le_univ _) hge)] at hm
    exact hm (mem_univ _)
  have htwo : 2 ≤ #(period (orbit t)) := one_lt_card.mpr
    ⟨t, (period_orbit _ _).mpr ⟨1, one_mul _⟩, 0, zero_period _, ht⟩
  obtain ⟨a,b,ha,hb,hab⟩ := h.two htwo hlt
  obtain ⟨x,hx,hxa⟩ := exit_point ha
  obtain ⟨y,hy,hyb⟩ := exit_point hb
  have hcard : #((S + {t}) \ S) ≤ 1 := by
    have hc := card_sdiff_add_card (S + {t}) S
    rw [union_comm] at hc
    omega
  have he := card_le_one_iff.mp hcard hx hy
  subst y
  exact hab (by simpa using period_sub hxa hyb)

end IntervalCubes.Kneser
