module

public import UniformCount.CenterTriangle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Replace any two particles with non-unimodular directions by two
copies of a shorter lattice vector in their centered parallelogram. -/

@[expose] public section
noncomputable section
namespace UniformCount.Center
open Finset
open Planar (Point)

variable {I : Type} [Fintype I] {v : I → Point} {p q : Point} {a : Vec} {b : ℝ}

def normSq (p : Point) : ℤ := p.1^2 + p.2^2

theorem norm_nn (p) : 0 ≤ normSq p := by unfold normSq; positivity

theorem small_pair (h : det p q ≠ 0) (hd : 1 < |det p q|) :
    ∃ (z : Point) (x y : ℝ), z ≠ 0 ∧ 2*|x| ≤ 1 ∧ 2*|y| ≤ 1 ∧
      real z = x • real p + y • real q := by
  obtain ⟨u,r,hu,d,hd',e⟩ := frame_of_ne (show p ≠ 0 by intro e; simp [det,e] at h)
  by_cases he : d = 1
  · rw [he,one_smul] at e
    subst p
    let m := det q r
    let n := det u q
    have hn : (1:ℝ) < |(n:ℝ)| := by exact_mod_cast hd
    have nz : (n:ℝ) ≠ 0 := abs_pos.mp (one_pos.trans hn)
    obtain ⟨k,hk⟩ := round ((m:ℝ)/n)
    refine ⟨k • u+r,_,1/n,?_,hk,?_,?_⟩
    · have eq : det u (k • u+r) = 1 := by
        have ee : det u (k • u+r) = det u (k • u)+det u r := by simp [det]; ring
        rw [ee,det_mul,det_self,mul_zero,zero_add]; exact hu
      intro e; rw [e] at eq; simp [det] at eq
    · have hn' : 2 ≤ |n| := by unfold n; omega
      rw [abs_div,abs_one,← mul_div_assoc,div_le_iff₀ (abs_pos.mpr nz),one_mul,mul_one]
      exact_mod_cast hn'
    have eq : real q = (m:ℝ) • real u + (n:ℝ) • real r := by
      rw [← real_mul,← real_mul,← map_add,hu.coords]
    rw [map_add,real_mul,eq,smul_add,smul_smul,smul_smul,
      one_div_mul_cancel nz,one_smul,show 1/(n:ℝ)*m = m/n by ring]
    module
  refine ⟨u,1/d,0,hu.ne,?_,by norm_num,?_⟩
  · rw [abs_div,abs_one,abs_of_pos (show (0:ℝ) < d by exact_mod_cast hd'),← mul_div_assoc,
      div_le_iff₀ (by exact_mod_cast hd'),one_mul,mul_one]
    exact_mod_cast (show 2 ≤ d by omega)
  rw [e,real_mul,smul_smul,one_div_mul_cancel (by exact_mod_cast hd'.ne'),one_smul,zero_smul,add_zero]

theorem norm_pair {z : Point} {x y : ℝ} (h : det p q ≠ 0) (hx : 2*|x| ≤ 1) (hy : 2*|y| ≤ 1)
    (e : real z = x • real p + y • real q) : 2*normSq z < normSq p + normSq q := by
  have bx : 0 ≤ 1-4*x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have by' : 0 ≤ 1-4*y^2 := by nlinarith [sq_abs y,abs_nonneg y]
  have id (a b : ℝ) : 0 ≤ a^2 + b^2 - 2*(x*a+y*b)^2 := by
    nlinarith [mul_nonneg bx (sq_nonneg a),mul_nonneg by' (sq_nonneg b),sq_nonneg (x*a-y*b)]
  have strict (a b : ℝ) (hn : x*a ≠ y*b) : 0 < a^2 + b^2 - 2*(x*a+y*b)^2 := by
    nlinarith [mul_nonneg bx (sq_nonneg a),mul_nonneg by' (sq_nonneg b),
      sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  have h0 := congrArg Prod.fst e
  have h1 := congrArg Prod.snd e
  simp only [real_fst,real_snd,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h0 h1
  have nz : (p.1:ℝ)*q.2-p.2*q.1 ≠ 0 := by unfold det at h; exact_mod_cast h
  suffices 2*((z.1:ℝ)^2+(z.2:ℝ)^2) < ((p.1:ℝ)^2+(p.2:ℝ)^2)+((q.1:ℝ)^2+(q.2:ℝ)^2) by
    unfold normSq; exact_mod_cast this
  rw [h0,h1]
  by_cases e1 : x*p.1 = y*q.1
  · by_cases e2 : x*p.2 = y*q.2
    · have x0 := (mul_eq_zero.mp (show x*((p.1:ℝ)*q.2-p.2*q.1) = 0 by
        nlinarith [congrArg (· * (q.2:ℝ)) e1,congrArg (· * (q.1:ℝ)) e2])).resolve_right nz
      rw [← e1,← e2,x0]
      have ne : (p.1:ℝ) ≠ 0 ∨ (p.2:ℝ) ≠ 0 := by by_contra! hh; simp [hh] at nz
      rcases ne with hn|hn <;> nlinarith [sq_pos_of_ne_zero hn]
    linarith [id p.1 q.1,strict p.2 q.2 e2]
  linarith [strict p.1 q.1 e1,id p.2 q.2]

def Lost (v : I → Point) (b : ℝ) (a : Vec) :=
  (∀ i, v i ≠ 0) ∧ ¬∃ x, Hit v (fun _ => b) a x

theorem Lost.swap (h : Lost v b a) {i j : I} (hn : i ≠ j)
    {z : Point} {x y : ℝ} (hz : z ≠ 0) (hx : 2*|x| ≤ 1) (hy : 2*|y| ≤ 1)
    (e : real z = x • real (v i) + y • real (v j)) [DecidableEq I] :
    Lost (fun k => if k = i ∨ k = j then z else v k) b a := by
  let u k := if k = i ∨ k = j then z else v k
  refine ⟨fun k => by dsimp only; split; exact hz; exact h.1 _,?_⟩
  rintro ⟨p,t,ht,he⟩
  let r k := if k = i then (t i+t j)*x else if k = j then (t i+t j)*y else t k
  have le : |t i+t j| ≤ b := by linarith [abs_add_le (t i) (t j),ht i,ht j]
  apply h.2
  refine ⟨p,r,fun k => ?_,?_⟩
  · unfold r
    split
    · rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left hx (abs_nonneg (t i+t j))]
    split
    · rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left hy (abs_nonneg (t i+t j))]
    exact ht k
  have hh := Columns.replace_two hn (fun k => t k • real (u k)) (fun k => r k • real (v k))
    (by intro k hi hj; simp [r,u,hi,hj])
  change mix u t = _ at he
  rw [← he]
  apply add_right_cancel (b := t i • real (u i) + t j • real (u j))
  unfold mix
  rw [hh]
  simp only [u,r,true_or,or_true,hn.symm,ite_true,ite_false,e]
  module

def Light (v : I → Point) (b : ℝ) :=
  ∀ p q, Frame p q → mass v (fun _ => b) p < 1

theorem minimize (h : Lost v b a) (hlight : Light v b) (hb : 0 ≤ b)
    (hm : 2+2*b < Fintype.card I*b) :
    ∃ u : I → Point, Lost u b a ∧ Light u b ∧ ∀ i j, |det (u i) (u j)| ≤ 1 := by
  classical
  let P (n : ℕ) := ∃ u : I → Point, Lost u b a ∧ Light u b ∧ (∑ i, normSq (u i)).toNat = n
  have ex : ∃ n, P n := ⟨_,v,h,hlight,rfl⟩
  obtain ⟨u,hu,light,he⟩ := Nat.find_spec ex
  refine ⟨u,hu,light,fun i j => ?_⟩
  by_contra! hd
  have hn : det (u i) (u j) ≠ 0 := abs_pos.mp (by omega)
  have hij : i ≠ j := by intro e; simp [e] at hn
  obtain ⟨z,x,y,hz,hx,hy,eq⟩ := small_pair hn hd
  let r k := if k = i ∨ k = j then z else u k
  have hr : Lost r b a := hu.swap hij hz hx hy eq
  have lr : Light r b := by
    intro p q hq
    by_contra! hg
    have sub : line r p ⊆ insert i (insert j (line u p)) := by
      intro k hk
      by_cases e : k = i ∨ k = j
      · simp only [mem_insert]; tauto
      have eq : r k = u k := ite_eq_right e
      exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
        ⟨mem_univ _,eq ▸ (mem_filter.mp hk).2⟩))
    have le : (line r p).card ≤ (line u p).card+2 := by
      have := card_le_card sub
      have := card_insert_le i (insert j (line u p))
      have := card_insert_le j (line u p)
      omega
    have hle : mass r (fun _ => b) p ≤ mass u (fun _ => b) p + 2*b := by
      simp only [mass,sum_const,nsmul_eq_mul]
      have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr le) hb
      push_cast at hh; linarith
    have hi := side_bound (w := fun _ => b) (fun _ => hb) r p
    rw [sum_const,card_univ,nsmul_eq_mul] at hi
    exact hr.2 (hq.hit (fun _ => hb) hr.1 hg (by linarith [light p q hq]) a)
  have hl := Nat.find_min' ex (m := (∑ i, normSq (r i)).toNat) ⟨_,hr,lr,rfl⟩
  have hsum := Columns.replace_two hij (fun k => normSq (u k)) (fun k => normSq (r k))
    (by intro k hi hj; simp [r,hi,hj])
  rw [show r i = z by simp [r],show r j = z by simp [r]] at hsum
  have := norm_pair hn hx hy eq
  have hp : 0 ≤ ∑ i, normSq (r i) := sum_nonneg fun i _ => norm_nn _
  omega

end UniformCount.Center
