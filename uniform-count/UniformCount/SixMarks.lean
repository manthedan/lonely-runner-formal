module

public import UniformCount.EvenMarks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Eliminate orders four and five and identify the only remaining
six-element pattern. Both upper edges are odd, as are the two lower
axes. Thus the odd sites at height two all have mark three. -/

@[expose] public section
namespace UniformCount.Columns
open Finset SiteFrame
open Planar (Point)

def toParity {n : ℕ} (h : 2 ∣ n) : ZMod n →+ ZMod 2 :=
  (ZMod.castHom h (ZMod 2)).toAddMonoidHom

abbrev modSix := toParity (show 2 ∣ 6 by decide)
def band : Finset (ZMod 6) := {2,3,4}

variable {a b : Point} {u : Seven} {q : ℕ} {χ : XYZ →+ ZMod q} {A : Finset (ZMod q)}

theorem Normal.no_prime (H : Normal a b u χ A) (hp : q.Prime) : False := by
  obtain ⟨z,hz,hn⟩ := prime_global hp (fun i => (H.hw i).1) H.avoid H.weight
    (columns a b) (χ ∘ columns a b)
  exact hn (H.hit _ hz)

theorem only_four : ∀ t : ZMod 4,
    0 ∉ ({t,t+1,t+1+1} : Finset _) →
    (({t,t+1,t+1+1} : Finset _).filter fun x => toParity (show 2 ∣ 4 by decide) x = 0).card ≤ 1 :=
  by decide

theorem only_six : ∀ t : ZMod 6,
    0 ∉ ({t,t+1,t+1+1} : Finset _) →
    1 < (({t,t+1,t+1+1} : Finset _).filter fun x => modSix x = 0).card →
    ({t,t+1,t+1+1} : Finset _) = band := by decide

theorem Normal.six (H : Normal a b u χ A) :
    ∃ ψ : XYZ →+ ZMod 6, Normal a b u ψ band := by
  obtain ⟨n,hl,hu,ψ,v,K⟩ := H.standard
  rcases show n = 4 ∨ n = 5 ∨ n = 6 by omega with rfl|rfl|rfl
  · exact ((K.even (toParity (show 2 ∣ 4 by decide))).not_ge (only_four v K.avoid)).elim
  · exact (K.no_prime (by decide)).elim
  exact ⟨ψ,by rwa [← only_six v K.avoid (K.even modSix)]⟩

theorem odd_edges : ∀ x y z : ZMod 6, x ≠ y → x ∈ band → x+z ∈ band →
    y ∈ band → y+z ∈ band → z ≠ 0 → modSix z = 1 := by decide

theorem band_pair : ∀ x y : ZMod 6, x ∈ band → y ∈ band → y+x ∈ band →
    modSix x = 0 ∧ modSix y = 0 := by decide

theorem side_eval (f : Point →+ ZMod 2) (p : Point) :
    f p = p.1 • f (1,0)+p.2 • f (0,1) := by
  have e : p = p.1 • ((1,0) : Point)+p.2 • ((0,1) : Point) := by ext <;> simp
  conv_lhs => rw [e,map_add,map_zsmul,map_zsmul]

variable {ψ : XYZ →+ ZMod 6}

theorem Normal.sides (H : Normal a b u ψ band) :
    modSix (side ψ a) = 1 ∧ modSix (side ψ b) = 1 ∧
    ∀ p, modSix (side ψ p) = (p.1:ZMod 2)+p.2 := by
  obtain ⟨hx,hy,hz,_⟩ := H.values
  obtain ⟨hw,hp⟩ := band_pair _ _ hx hy hz
  let f := modSix.comp (side ψ)
  have e : f a+f b = 0 := by
    rw [level_mark,map_add,map_zsmul,map_add (side ψ),map_add,show (2:ℤ) •
      modSix (ψ (level 1 0)) = 0 from (show ∀ x : ZMod 2, (2:ℤ) • x = 0 by decide) _,zero_add] at hp
    exact hp
  have zero (p : Point) (h : p = a ∨ p = b) (he : f p = 0) : side ψ p = 0 := by
    by_contra hn
    obtain ⟨x,y,hxy,hx,hy,hz,ht⟩ := H.repeat_edge h hn
    exact zero_ne_one (he.symm.trans (odd_edges _ _ _ hxy hx hy hz ht hn))
  have both : f a = 1 ∧ f b = 1 := by
    rcases (show ∀ x y : ZMod 2, x+y = 0 → (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 0)
      by decide) _ _ e with ok|no
    · exact ok
    exact (H.not_binary (by rw [zero a (.inl rfl) no.1,add_zero])
      (by rw [zero b (.inr rfl) no.2,add_zero])).elim
  have diag : f (1,0)+f (0,1) = 0 := by rw [← map_add]; exact hw
  have base : f (1,0) = 1 ∧ f (0,1) = 1 := by
    rcases (show ∀ x y : ZMod 2, x+y = 0 → (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 0)
      by decide) _ _ diag with ok|no
    · exact ok
    have e' := side_eval f a
    simp [both.1,no.1,no.2] at e'
  refine ⟨both.1,both.2,fun p => ?_⟩
  change f p = _
  rw [side_eval,base.1,base.2,zsmul_eq_mul,zsmul_eq_mul,mul_one,mul_one]

theorem Normal.odd (H : Normal a b u ψ band) {p : Point}
    (hp : (p.1:ZMod 2)+p.2 = 1) (hs : Site (columns a b) u (level 2 p)) :
    ψ (level 2 p) = 3 := by
  apply (show ∀ x ∈ band, modSix x = 1 → x = 3 by decide) _ (H.mark hs)
  rw [level_mark,map_add,map_zsmul,H.sides.2.2,hp,show (2:ℤ) • modSix (ψ (level 1 0)) = 0
    from (show ∀ x : ZMod 2, (2:ℤ) • x = 0 by decide) _,zero_add]

end UniformCount.Columns
