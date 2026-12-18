module

public import UniformCount.ThreeMarks
public import UniformCount.PrimeSite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! An unsupported prime-order hit forces a pair of dependent columns
modulo the prime in the generated lattice. Work on the positive support,
which can be smaller than the full face. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ} {z : I → ℤ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

namespace Tight
variable (H : Tight y w c A)
include H

theorem axis_multiple [DecidableEq I] {i j k : I} {r : ℝ} (h : Diagonal y i j k r) :
    ∃ m : ℤ, y i = m • (y k-y j) := by
  have hr := h.2.2.2.1
  let m := ⌊1/r⌋
  have h1 : (m:ℝ)*r ≤ 1 := (le_div_iff₀ hr).mp (Int.floor_le _)
  have h2 : 1 < ((m:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)
  have he : (m:ℝ)*r = 1 := by
    by_contra hn
    have hx := H.min_axis h 1 (-m) (by push_cast; linarith [h1.lt_of_ne hn])
    push_cast at hx; linarith
  refine ⟨m,?_⟩
  ext l
  rw [Pi.smul_apply,Pi.sub_apply,zsmul_eq_mul,Int.cast_id]
  have hh : (y i l:ℝ) = (m:ℝ)*(y k l-(y j l:ℝ)) := by
    rw [h.2.2.2.2.2 l,one_mul,add_sub_cancel_right,← mul_assoc,he,one_mul]
  exact_mod_cast hh

theorem pair_generates [DecidableEq I] {S : Finset I}
    (hs : S.Nonempty) (hc : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, triple (y i) (y j) (y k) = 0) :
    (∃ i j : I, i ≠ j ∧
      (∀ g : I → ℤ, (∀ l ∉ S, g l = 0) → ∃ a b : ℤ, eval y g = a • y i+b • y j) ∧
      (∀ a b : ℤ, ∃ g : I → ℤ, (∀ l ∉ S, g l = 0) ∧ eval y g = a • y i+b • y j)) ∨
    ∃ i : I, S = {i} := by
  by_cases small : S.card ≤ 1
  · obtain ⟨i,hi⟩ := hs
    exact Or.inr ⟨i,eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simpa) |>.symm⟩
  left
  have le : S.card ≤ 3 := by
    obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp (by omega : 1 < S.card)
    exact H.hv.plane_set H.apart H.hn hne S (hc i hi j hj)
  suffices ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ l ∈ S, ∃ a b : ℤ, y l = a • y i+b • y j by
    obtain ⟨i,hi,j,hj,hij,gen⟩ := this
    refine ⟨i,j,hij,fun g hg => ?_,fun a b => ?_⟩
    · have rep l : ∃ a b : ℤ, g l • y l = a • y i+b • y j := by
        by_cases hm : l ∈ S
        · obtain ⟨a,b,e⟩ := gen l hm
          exact ⟨g l*a,g l*b,by rw [e,smul_add,mul_smul,mul_smul]⟩
        exact ⟨0,0,by simp [hg l hm]⟩
      choose a b he using rep
      exact ⟨∑ l, a l,∑ l, b l,by
        change (∑ l, g l • y l) = _; simp only [he,sum_add_distrib,sum_smul]⟩
    exact ⟨Pi.single i a+Pi.single j b,fun l hl => by
      simp [show l ≠ i by rintro rfl; contradiction,show l ≠ j by rintro rfl; contradiction],
      by rw [map_add]; simp [eval,Pi.single_apply]⟩
  by_cases h2 : S.card = 2
  · obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp h2
    refine ⟨i,by simp,j,by simp,hn,?_⟩
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact ⟨1,0,by simp⟩
    exact ⟨0,1,by simp⟩
  obtain ⟨i,hi,j,hj,k,hk,r,h⟩ := H.hv.triangle H.hi H.hn (show S.card = 3 by omega) hc
  obtain ⟨m,he⟩ := H.axis_multiple h
  refine ⟨k,hk,j,hj,h.2.2.1.symm,?_⟩
  intro l hl
  rw [h.eq_set hi hj hk le] at hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl|rfl
  · exact ⟨m,-m,by rw [he,smul_sub,neg_smul,sub_eq_add_neg]⟩
  · exact ⟨0,1,by simp⟩
  exact ⟨1,0,by simp⟩

end Tight


def DependentPair (y : I → XYZ) (q : ℕ) :=
  ∃ i j : I, i ≠ j ∧ ∃ (a b : ℤ) (z : I → ℤ),
    ¬(q:ℤ) ∣ a ∧ a • y i+b • y j = (q:ℤ) • eval y z

namespace Tight
variable (H : Tight y w c A)
include H

theorem divide_on_face [DecidableEq I] {S : Finset I}
    (hs : S.Nonempty) (hc : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, triple (y i) (y j) (y k) = 0)
    (good : ¬DependentPair y q) {g : I → ℤ} (hg : ∀ l ∉ S, g l = 0)
    (he : eval y g = (q:ℤ) • eval y z) :
    ∃ u : I → ℤ, (∀ l ∉ S, u l = 0) ∧ eval y u = eval y z := by
  have dv {i j} (hne : i ≠ j) {a b : ℤ} (h : a • y i+b • y j = (q:ℤ) • eval y z) :
      (q:ℤ) ∣ a := by_contra fun hn => good ⟨i,j,hne,a,b,z,hn,h⟩
  have nz : (q:ℤ) ≠ 0 := by exact_mod_cast H.hq.ne'
  rcases H.pair_generates hs hc with ⟨i,j,hij,h1,h2⟩|⟨i,rfl⟩
  · obtain ⟨a,b,e⟩ := h1 g hg
    have h := e.symm.trans he
    obtain ⟨a',ha⟩ := dv hij h
    obtain ⟨b',hb⟩ := dv hij.symm ((add_comm ..).trans h)
    obtain ⟨u,hu,hu'⟩ := h2 a' b'
    refine ⟨u,hu,(smul_right_inj nz).mp ?_⟩
    rw [hu',smul_add,← mul_smul,← mul_smul,← ha,← hb,h]
  obtain ⟨j,hj⟩ : ∃ j, i ≠ j := by
    by_contra! h
    obtain ⟨l,m,n,hn⟩ := H.rank
    simp [← h m,← h n,← h l,triple_formula] at hn
    apply hn; ring
  have h : g i • y i = (q:ℤ) • eval y z := by
    rw [← he]; symm
    exact sum_eq_single i (fun l _ hl => by rw [hg l (by simpa),zero_smul]) (by simp)
  obtain ⟨a,ha⟩ := dv hj (b := 0) (by simpa using h)
  refine ⟨Pi.single i a,fun l hl => by simp [show l ≠ i from fun h => hl (mem_singleton.mpr h)],
    (smul_right_inj nz).mp ?_⟩
  rw [show eval y (Pi.single i a) = a • y i by simp [eval,Pi.single_apply],← mul_smul,← ha,h]

theorem prime_pair (hp : q.Prime)
    (desc : ∀ u b, eval y u = eval y b → eval c u = eval c b) : DependentPair y q := by
  classical
  by_contra good
  obtain ⟨k,u,z,hu,hm,he,hz⟩ := prime_lattice_site hp y w (fun i => (H.hw i).1) c A H.avoid
    (by simpa using H.weight)
  let n := q^k
  have hn : 0 < (n:ℝ) := by exact_mod_cast pow_pos hp.pos k
  let t (i) := (u i:ℝ)/n
  have ht (i) : 0 ≤ t i ∧ t i < w i :=
    ⟨div_nonneg (by positivity) hn.le,(div_lt_iff₀ hn).mpr (by rw [mul_comm]; exact hu i)⟩
  have hpos : 0 < ∑ i, t i := by
    unfold t; rw [← sum_div,← Nat.cast_sum]; exact div_pos (Nat.cast_pos.mpr hm) hn
  have eq (l) : ∑ i, t i*y i l = (eval y z l:ℝ) := by
    have e := congrFun he l
    rw [eval_apply,Pi.smul_apply,nsmul_eq_mul] at e
    have h' : ∑ i, (u i:ℝ)*y i l = (n:ℝ)*eval y z l := by unfold n; exact_mod_cast e
    simp only [t,div_mul_eq_mul_div,← sum_div,h']
    field_simp
  have ho : ¬OpenCounts y w t := by
    intro h
    obtain ⟨s,hs,_⟩ := H.open_witness h eq
    exact hz (H.trap _ _ hs)
  obtain ⟨F,hf,h⟩ := separate_edge (fun i => (H.hw i).1) ht ho
  let S := univ.filter fun i => t i ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact ⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩
  have sub : S ⊆ univ.filter fun i => F i = 0 := by
    intro i hi
    have hh := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (ht j).1 (hf.pos j))).mp h i (mem_univ _)
    exact mem_filter.mpr ⟨mem_univ _,(mul_eq_zero.mp hh).resolve_left (mem_filter.mp hi).2⟩
  have hc i hi j hj l hl := ((hf.flat H.apart) i (sub hi) j (sub hj) l).mpr (.inl (sub hl))
  have aux (m : ℕ) (g : I → ℤ) (hg : ∀ l ∉ S, g l = 0)
      (e : eval y g = (q^m:ℕ) • eval y z) :
      ∃ b : I → ℤ, (∀ l ∉ S, b l = 0) ∧ eval y b = eval y z := by
    induction m generalizing g with
    | zero => exact ⟨g,hg,by simpa using e⟩
    | succ m ih =>
      have eq' : eval y g = (q:ℤ) • eval y ((q^m:ℕ) • z) := by
        rw [e,pow_succ',mul_smul,map_nsmul,natCast_zsmul]
      obtain ⟨b,hb,hb'⟩ := H.divide_on_face hs hc good hg eq'
      rw [map_nsmul] at hb'
      exact ih b hb hb'
  obtain ⟨b,hb,eb⟩ := aux k _ (by
    intro i hi
    have hti : t i = 0 := by simpa [S] using hi
    have : (u i:ℝ) = 0 := (div_eq_zero_iff.mp hti).resolve_right hn.ne'
    exact_mod_cast this) he
  have wit : Witness y w t b := ⟨fun i => ⟨(ht i).1,fun _ => (ht i).2,
    fun hi => hb i (by simp [S,hi])⟩,hpos,by rwa [eb]⟩
  exact hz (desc _ _ eb ▸ H.trap _ _ wit)

end Tight

end UniformCount.Columns
