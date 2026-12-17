module

public import EvenCubes.CellCount

/-! # Grouping four coprime parts into cells

The orbits on blocks give a multiset of nonempty cells. Coprimality rules
out a single cell and also rules out the case of four singleton cells.
-/

public section
namespace EvenCubes
open Equiv Multiset

private theorem four_map (a c d e : ℕ) :
    (Finset.univ : Finset (Fin 4)).val.map ![a,c,d,e] = {a,c,d,e} := by
  rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp

/-- Equal multisets of four parts give an actual reordering of positions,
including when values repeat. -/
theorem perm_four_of_parts {x y z w a c d e : ℕ}
    (h : ({x,y,z,w} : Multiset ℕ) = {a,c,d,e}) :
    ∃ π : Perm (Fin 4), let s := ![a,c,d,e]
                       (s (π 0), s (π 1), s (π 2)) = (x,y,z) := by
  let f := ![x,y,z,w]
  let g := ![a,c,d,e]
  have he : Finset.univ.val.map f = Finset.univ.val.map g :=
    (four_map ..).trans (h.trans (four_map ..).symm)
  have hc (k : ℕ) : Fintype.card {i // f i = k} = Fintype.card {i // g i = k} := by
    have hh := congrArg (Multiset.count k) he
    simp only [Multiset.count_map, eq_comm (a := k)] at hh
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hh
  let E := fun k => Fintype.equivOfCardEq (hc k)
  refine ⟨Equiv.ofFiberEquiv E, ?_⟩
  exact Prod.ext (Equiv.ofFiberEquiv_map E 0)
    (Prod.ext (Equiv.ofFiberEquiv_map E 1) (Equiv.ofFiberEquiv_map E 2))

namespace Imprimitive

/-- Each cell is an orbit of blocks. Its parameter is the length of that orbit. -/
@[expose] def Cell (b : ℕ) (s : Multiset ℕ) : Prop :=
  ∃ u : ℕ, 0 < u ∧ s.sum = u * b ∧ ∀ a ∈ s, 0 < a ∧ u ∣ a

variable {n x y z w b : ℕ}

private theorem common_eq_one (hcop : Nat.Coprime (Nat.gcd (Nat.gcd x y) z) n)
    {u : ℕ} (hn : u ∣ n) (h : ∀ a ∈ ({x,y,z,w} : Multiset ℕ), u ∣ a) : u = 1 := by
  have hu := Nat.dvd_gcd (Nat.dvd_gcd (h x (by simp)) (h y (by simp))) (h z (by simp))
  exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hu hn)

private theorem cell_pos (hb : 1 < b) {s : Multiset ℕ} (hs : Cell b s) :
    0 < s.card := by
  obtain ⟨u, hu, h, _⟩ := hs
  by_contra! hh
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hh), sum_zero] at h
  exact (Nat.mul_pos hu (by omega : 0 < b)).ne h

private theorem not_all_singleton {D : Multiset (Multiset ℕ)} (hb : 1 < b) (hd : b ∣ n)
    (hcop : Nat.Coprime (Nat.gcd (Nat.gcd x y) z) n)
    (hs : D.join = {x,y,z,w}) (hc : ∀ s ∈ D, Cell b s) :
    ∃ s ∈ D, 2 ≤ s.card := by
  by_contra! h
  apply hb.ne'
  apply common_eq_one hcop hd (w := w)
  intro a ha
  rw [← hs, mem_join] at ha
  obtain ⟨s, hs, ha⟩ := ha
  have hpos := cell_pos hb (hc s hs)
  have hlt := h s hs
  obtain ⟨c, rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
  obtain ⟨u, _, he, _⟩ := hc _ hs
  rw [mem_singleton.mp ha, ← sum_singleton c, he]
  exact dvd_mul_left _ _

private theorem cells_le_parts {D : Multiset (Multiset ℕ)} (hb : 1 < b)
    (hc : ∀ s ∈ D, Cell b s) : D.card ≤ D.join.card := by
  rw [card_join]
  simpa using sum_map_le_sum_map (fun _ => 1) Multiset.card
    (s := D) (fun s hs => cell_pos hb (hc s hs))

private theorem finish (hb : b ∈ n.divisors) {a c d e : ℕ}
    (h : ({x,y,z,w} : Multiset ℕ) = {a,c,d,e}) (hg : CellCount.Grouped n b a c d e) :
    HasCellPartition n (x,y,z) :=
  ⟨b, hb, a, c, d, e, hg, perm_four_of_parts h⟩

private theorem one_three {a c d e : ℕ} (hb : b ∈ n.divisors)
    (h : ({x,y,z,w} : Multiset ℕ) = {a,c,d,e}) (hn : x+y+z+w = n)
    (hc : Cell b {a}) (ht : Cell b {c,d,e}) : HasCellPartition n (x,y,z) := by
  obtain ⟨u, hu, h1, h1'⟩ := hc
  obtain ⟨v, hv, h2, h2'⟩ := ht
  have he := congrArg Multiset.sum h
  simp at h1 h2 he
  refine finish hb h ⟨(h1' a (by simp)).1, (h2' c (by simp)).1, (h2' d (by simp)).1,
    (h2' e (by simp)).1, Or.inl ⟨u,v,hu,hv,?_,h1,(h2' c (by simp)).2,
      (h2' d (by simp)).2,(h2' e (by simp)).2,by omega⟩⟩
  rw [show n = (u+v)*b by rw [add_mul]; omega, Nat.mul_div_cancel _ (Nat.pos_of_mem_divisors hb)]

private theorem two_two {a c d e : ℕ} (hb : b ∈ n.divisors)
    (h : ({x,y,z,w} : Multiset ℕ) = {a,c,d,e}) (hn : x+y+z+w = n)
    (hc : Cell b {a,c}) (ht : Cell b {d,e}) : HasCellPartition n (x,y,z) := by
  obtain ⟨u, hu, h1, h1'⟩ := hc
  obtain ⟨v, hv, h2, h2'⟩ := ht
  have he := congrArg Multiset.sum h
  simp at h1 h2 he
  refine finish hb h ⟨(h1' a (by simp)).1, (h1' c (by simp)).1, (h2' d (by simp)).1,
    (h2' e (by simp)).1, Or.inr (Or.inl ⟨u,v,hu,hv,?_,(h1' a (by simp)).2,
      (h1' c (by simp)).2,h1,(h2' d (by simp)).2,(h2' e (by simp)).2,h2⟩)⟩
  rw [show n = (u+v)*b by rw [add_mul]; omega, Nat.mul_div_cancel _ (Nat.pos_of_mem_divisors hb)]

private theorem one_one_two {a c d e : ℕ} (hb : b ∈ n.divisors)
    (h : ({x,y,z,w} : Multiset ℕ) = {a,c,d,e}) (hn : x+y+z+w = n)
    (hc : Cell b {a}) (ht : Cell b {c}) (hr : Cell b {d,e}) :
    HasCellPartition n (x,y,z) := by
  obtain ⟨u, hu, h1, h1'⟩ := hc
  obtain ⟨v, hv, h2, h2'⟩ := ht
  obtain ⟨r, hr, h3, h3'⟩ := hr
  have he := congrArg Multiset.sum h
  simp at h1 h2 h3 he
  refine finish hb h ⟨(h1' a (by simp)).1, (h2' c (by simp)).1, (h3' d (by simp)).1,
    (h3' e (by simp)).1, Or.inr (Or.inr ⟨u,v,r,hu,hv,hr,?_,h1,h2,
      (h3' d (by simp)).2,(h3' e (by simp)).2,h3⟩)⟩
  rw [show n = (u+v+r)*b by rw [add_mul,add_mul]; omega,
    Nat.mul_div_cancel _ (Nat.pos_of_mem_divisors hb)]

/-- The only possible cell sizes are 1+3, 2+2 and 1+1+2. -/
theorem grouped {D : Multiset (Multiset ℕ)} (hb : 1 < b) (hlt : b < n) (hd : b ∣ n)
    (hcop : Nat.Coprime (Nat.gcd (Nat.gcd x y) z) n) (hn : x+y+z+w = n)
    (hs : D.join = {x,y,z,w}) (hc : ∀ s ∈ D, Cell b s) : HasCellPartition n (x,y,z) := by
  have hd' := Nat.mem_divisors.mpr ⟨hd, by omega⟩
  obtain ⟨s, hm, h2⟩ := not_all_singleton hb hd hcop hs hc
  have cs := hc s hm
  obtain ⟨R,rfl⟩ := exists_cons_of_mem hm
  have cr : ∀ t ∈ R, Cell b t := fun t ht => hc t (mem_cons_of_mem ht)
  rw [join_cons] at hs
  have h4 := congrArg Multiset.card hs
  simp only [card_add, insert_eq_cons, card_cons, card_singleton] at h4
  have hle := cells_le_parts hb cr
  rcases (show R.card = 0 ∨ R.card = 1 ∨ R.card = 2 by omega) with h | h | h
  · obtain rfl := card_eq_zero.mp h
    rw [join_zero,add_zero] at hs
    rw [hs] at cs
    obtain ⟨u,hu,he,hu'⟩ := cs
    simp at he
    have hn' : n = u*b := by omega
    have := common_eq_one hcop (show u ∣ n from ⟨b,hn'⟩) (w := w)
      (fun a ha => (hu' a ha).2)
    rw [this,one_mul] at hn'
    omega
  · obtain ⟨t,rfl⟩ := card_eq_one.mp h
    rw [singleton_join] at hs h4
    have ct := cr t (by simp)
    have hp := cell_pos hb ct
    rcases (show t.card = 1 ∨ t.card = 2 by omega) with h | h
    · obtain ⟨a,rfl⟩ := card_eq_one.mp h
      obtain ⟨c,d,e,rfl⟩ := card_eq_three.mp (show s.card = 3 by omega)
      refine one_three hd' ?_ hn ct cs
      rw [← hs,add_comm,singleton_add]
      rfl
    · obtain ⟨a,c,rfl⟩ := card_eq_two.mp h
      obtain ⟨d,e,rfl⟩ := card_eq_two.mp (show s.card = 2 by omega)
      refine two_two hd' ?_ hn ct cs
      rw [← hs,add_comm]
      simp only [insert_eq_cons,cons_add,singleton_add]
  · obtain ⟨t,r,rfl⟩ := card_eq_two.mp h
    have ct := cr t (by simp)
    have cq := cr r (by simp)
    have ht := cell_pos hb ct
    have hr := cell_pos hb cq
    simp only [insert_eq_cons,join_cons,singleton_join,card_add] at h4 hs
    obtain ⟨a,rfl⟩ := card_eq_one.mp (show t.card = 1 by omega)
    obtain ⟨c,rfl⟩ := card_eq_one.mp (show r.card = 1 by omega)
    obtain ⟨d,e,rfl⟩ := card_eq_two.mp (show s.card = 2 by omega)
    refine one_one_two hd' ?_ hn ct cq cs
    refine hs.symm.trans ?_
    rw [add_comm,add_assoc,singleton_add,singleton_add]
    rfl

end Imprimitive
end EvenCubes
