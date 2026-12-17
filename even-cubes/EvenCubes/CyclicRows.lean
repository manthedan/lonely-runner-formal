module

public import EvenCubes.CyclicPeriod
public import EvenCubes.Links

/-! # Coordinates inside rows of a cleaned link

An integer `v` in row `i` has coordinate `v/g` in the cyclic group of
order `k = m/g`. This identifies the refined lifts with the cosets in the
row and allows the carry to be absorbed by translating the output.
-/

@[expose] public section

namespace EvenCubes.Cyclic
open Finset Kneser
open scoped Pointwise

variable {g k q m : ℕ} {Z : Finset ℕ} {i j : ZMod g} {v w : ℕ}

/-- The occupied coordinates in a single row. -/
def row (k : ℕ) (Z : Finset ℕ) (i : ZMod g) : Finset (ZMod k) :=
  (Z.filter fun v : ℕ => (v : ZMod g) = i).image fun v => ↑(v/g)

theorem row_nonempty (k : ℕ) :
    i ∈ Z.image (Nat.cast : ℕ → ZMod g) ↔ (row k Z i).Nonempty := by
  simp only [row, image_nonempty, filter_nonempty_iff, mem_image]

variable [NeZero k] [NeZero m]

omit [NeZero m] in
private theorem row_coords (hm : m = g * k) (hv : (v : ZMod g) = i) :
    (v : ZMod m) = ↑i.val + steps hm ↑(v / g) := by
  rw [steps_nat, ← Nat.cast_add, ← hv, ZMod.val_natCast, Nat.mod_add_div]

omit [NeZero m] in
theorem row_card (hm : m = g * k) (hs : Symmetric m Z) (i : ZMod g) :
    #(row k Z i) = #(Z.filter fun v : ℕ => (v : ZMod g) = i) := by
  apply card_image_of_injOn
  intro v hv w hw h
  obtain ⟨hv,hvi⟩ := mem_filter.mp hv
  obtain ⟨hw,hwi⟩ := mem_filter.mp hw
  dsimp only at h
  have he : (v : ZMod m) = ↑w := by
    rw [row_coords hm hvi, row_coords hm hwi, h]
  exact ((ZMod.natCast_eq_natCast_iff ..).mp he).eq_of_lt_of_lt
    (hs _ hv).2.1 (hs _ hw).2.1

private theorem cast_coprime (h : IsCoprime (v : ZMod g) (w : ZMod g)) :
    Nat.Coprime (Nat.gcd v w) g := by
  by_contra hn
  obtain ⟨p,hp,hp',hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  obtain ⟨hv,hw⟩ := Nat.dvd_gcd_iff.mp hp'
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a,b,hab⟩ := h.map (ZMod.castHom hg (ZMod p))
  rw [map_natCast, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hv,
    (ZMod.natCast_eq_zero_iff _ _).mpr hw, mul_zero, mul_zero, zero_add] at hab
  have : Fact p.Prime := ⟨hp⟩
  exact (zero_ne_one : (0 : ZMod p) ≠ 1) hab

omit [NeZero k] [NeZero m] in
private theorem avoid {d : ℕ} (hs : Symmetric m Z) (ht : testedPairs m d Z = ∅)
    {u : ℕ} (hv : v ∈ Z) (hw : w ∈ Z) (hu : u ∈ Z)
    (h : IsCoprime (v : ZMod d) (w : ZMod d)) (he : (v : ZMod m) + w = u) : False := by
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff] at he
  have hmod : (v + w) % m = u := Eq.trans he (Nat.mod_eq_of_lt (hs _ hu).2.1)
  have hp : (v,w) ∈ testedPairs m d Z :=
    mem_testedPairs.mpr ⟨⟨hv,hw⟩,hmod.symm ▸ hu,cast_coprime h⟩
  simp only [ht, notMem_empty] at hp

variable [NeZero g]

/-- For a primitive triple of rows, translate the output by the negative
carry. A solution in these coordinates would give a tested pair. -/
theorem row_disjoint_map {d : ℕ} (π : ZMod g →+* ZMod d) (hm : m = g * k) (hs : Symmetric m Z) (ht : testedPairs m d Z = ∅)
    (hcop : IsCoprime (π i) (π j)) :
    ∃ c : ZMod k, Disjoint (row k Z i + row k Z j) (row k Z (i+j) + {c}) := by
  have hd : g ∣ m := ⟨_, hm⟩
  obtain ⟨c,hc⟩ := exists_steps hm ((↑(i+j).val : ZMod m) - i.val - j.val)
    (by simp only [ZMod.cast_sub hd, ZMod.cast_natCast hd, ZMod.natCast_zmod_val]; abel)
  refine ⟨c, disjoint_left.mpr ?_⟩
  intro a ha hb
  obtain ⟨b,hb',d,hd',rfl⟩ := mem_add.mp ha
  obtain ⟨f,hf,c',hc',he⟩ := mem_add.mp hb
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb'
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hd'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
  obtain ⟨hv,hvi⟩ := mem_filter.mp hv
  obtain ⟨hw,hwj⟩ := mem_filter.mp hw
  obtain ⟨hu,huk⟩ := mem_filter.mp hu
  apply avoid hs ht hv hw hu (by rw [← hvi, ← hwj, map_natCast, map_natCast] at hcop; exact hcop)
  rw [row_coords hm hvi, row_coords hm hwj, row_coords hm huk, add_add_add_comm,
    ← map_add, ← he, map_add, mem_singleton.mp hc', hc]
  abel

theorem row_disjoint (hm : m = g * k) (hs : Symmetric m Z) (ht : testedPairs m g Z = ∅)
    (hcop : IsCoprime i j) :
    ∃ c : ZMod k, Disjoint (row k Z i + row k Z j) (row k Z (i+j) + {c}) :=
  row_disjoint_map (RingHom.id _) hm hs ht hcop

variable [NeZero q]

omit [NeZero k] [NeZero m] in
private theorem card_lifts (hd : q ∣ k) (Z : Finset ℕ) (i : ZMod g) :
    #((row k Z i).image (ZMod.cast : ZMod k → ZMod q)) =
    #((Z.filter fun v : ℕ => (v : ZMod g) = i).image (Nat.cast : ℕ → ZMod (g*q))) := by
  let t : ZMod q → ZMod (g*q) := fun r => (↑i.val : ZMod (g*q)) + steps rfl r
  have ht : Function.Injective t := fun _ _ h => steps_injective rfl (add_left_cancel h)
  rw [← card_image_of_injective _ ht, row, image_image, image_image]
  congr 1
  apply image_congr
  intro v hv
  simp only [Function.comp_apply, ZMod.cast_natCast hd]
  exact (row_coords (k := q) rfl (mem_filter.mp hv).2).symm

omit [NeZero m] in
theorem card_row_period (P : Finset (ZMod k)) (hk : k = q * #(period P))
    (Z : Finset ℕ) (i : ZMod g) :
    #(row k Z i + period P) =
      #((Z.filter fun v : ℕ => (v : ZMod g) = i).image (Nat.cast : ℕ → ZMod (g*q))) *
        #(period P) := by
  rw [card_period_add hk, card_lifts (show q ∣ k from ⟨_,hk⟩)]

end EvenCubes.Cyclic
