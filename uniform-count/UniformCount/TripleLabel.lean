module

public import UniformCount.ProgressionMarks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! If three allowed marks form a progression of order above six,
their labels 0,1,2 preserve the reflection identities over the integers.
The cubic moment at the origin then contradicts avoidance of zero. -/

@[expose] public section
namespace UniformCount.Columns
open Finset SiteFrame
open Planar (Point)

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}

theorem triple_moment (hm : 6 < ∑ i, w i) (L : XYZ →+ ℤ) (D d : ℤ)
    (h : ∀ x, Site y w x → L x+d = 0 ∨ L x+d = D ∨ L x+d = D*2) :
    d = 0 ∨ d = D ∨ d = D*2 := by
  by_contra! he
  let P : MvPolynomial (Fin 3) ℤ :=
    (∑ i, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i) + MvPolynomial.C d
  have hP : P.totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_add ..).trans
    apply max_le _ (by rw [MvPolynomial.totalDegree_C]; decide)
    apply (MvPolynomial.totalDegree_finsetSum ..).trans
    apply Finset.sup_le
    intro l _
    apply (MvPolynomial.totalDegree_mul ..).trans
    rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X]
  have hp (x : XYZ) : MvPolynomial.eval x P = L x+d := by
    have e : (∑ i, x i • (Pi.single i 1 : XYZ)) = x := by
      funext l; simp [Finset.sum_apply,Pi.single_apply]
    have eq := congrArg L e
    simp only [map_sum,map_zsmul] at eq
    simp only [zsmul_eq_mul,Int.cast_id] at eq
    simp [P,← eq,mul_comm]
  let R (m : ℤ) := P + MvPolynomial.C (-m)
  have hr (m) : (R m).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add ..).trans (max_le hP (by rw [MvPolynomial.totalDegree_C]; decide))
  let Q := P * R D * R (D*2)
  have hQ : Q.totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add
      ((MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add hP (hr _))) (hr _))
  have hq (x : XYZ) : MvPolynomial.eval x Q = (L x+d)*(L x+d-D)*(L x+d-D*2) := by
    simp [Q,R,hp,sub_eq_add_neg]
  obtain ⟨t,z,ht,ho⟩ := polynomial_witness y w Q
    (by rw [hq,map_zero,zero_add]
        exact mul_ne_zero (mul_ne_zero he.1 (sub_ne_zero.mpr he.2.1)) (sub_ne_zero.mpr he.2.2))
    (by have : (Q.totalDegree:ℝ) ≤ 3 := by exact_mod_cast hQ
        linarith)
  rw [hq] at ho
  rcases h _ ⟨_,_,ht,rfl⟩ with e|e|e <;> simp [e] at ho

variable {a b : Point} {u : Seven} {q : ℕ} {χ : XYZ →+ ZMod q}
  {A : Finset (ZMod q)} {s t : ZMod q}

theorem mark_labels {x t s : ZMod q} (h : x ∈ ({t,t+s,t+s+s} : Finset _)) :
    ∃ l : ℤ, (l = 0 ∨ l = 1 ∨ l = 2) ∧ x = t+l • s := by
  simp only [mem_insert,mem_singleton] at h
  rcases h with h|h|h
  · exact ⟨0,.inl rfl,by simpa using h⟩
  · exact ⟨1,.inr (.inl rfl),by simpa using h⟩
  exact ⟨2,.inr (.inr rfl),by simpa [two_smul,add_assoc] using h⟩

theorem preserves_three (hs : 6 < addOrderOf s) {f : XYZ → ℤ}
    (hf : ∀ x, Site y w x → (f x = 0 ∨ f x = 1 ∨ f x = 2) ∧ χ x = t+f x • s) :
    Preserves y w f := by
  intro X hx i z hz e
  have eq := congrArg χ e
  simp only [map_sum,map_add,fun j => (hf _ (hx j)).2,(hf _ hz).2,sum_add_distrib,
    ← sum_smul,sum_const,card_univ,Fintype.card_fin] at eq
  let l := (∑ j, f (X j))-(f z+f z+(f (X i)+f (X i)))
  have h : l • s = 0 := by
    unfold l
    rw [sub_smul,add_smul,add_smul,add_smul]
    linear_combination (norm := abel) eq
  have bound (x) (h : Site y w x) : 0 ≤ f x ∧ f x ≤ 2 := by
    rcases (hf x h).1 with h|h|h <;> omega
  have lo := sum_nonneg (s := univ.erase i) (fun j _ => (bound _ (hx j)).1)
  have hi := sum_le_sum (s := univ.erase i) (fun j _ => (bound _ (hx j)).2)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hi
  norm_num at hi
  have ei := sum_erase_add univ (fun j => f (X j)) (mem_univ i)
  have d := Int.natCast_dvd.mp (addOrderOf_dvd_iff_zsmul_eq_zero.mpr h)
  apply sub_eq_zero.mp
  change l = 0
  by_contra hn
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) d
  have he := bound _ hz
  have he' := bound _ (hx i)
  unfold l at *
  omega

theorem Normal.short (H : Normal a b u χ A) (he : A = {t,t+s,t+s+s}) : addOrderOf s ≤ 6 := by
  by_contra! hs
  classical
  let f (x : XYZ) := if h : Site (columns a b) u x then
    (mark_labels (he ▸ H.mark h : χ x ∈ ({t,t+s,t+s+s} : Finset _))).choose else 0
  have spec x (hx : Site (columns a b) u x) :
      (f x = 0 ∨ f x = 1 ∨ f x = 2) ∧ χ x = t+f x • s := by
    unfold f; rw [dite_eq_left hx]
    exact (mark_labels (he ▸ H.mark hx : χ x ∈ ({t,t+s,t+s+s} : Finset _))).choose_spec
  obtain ⟨v,z,hv,hp⟩ := H.interior
  obtain ⟨L,D,d,hD,hL⟩ := H.lift_label hv hp (preserves_three hs spec)
  obtain ⟨l,hl,hl'⟩ := H.origin_label hv hp (H.descends_three H.card) f t s (by
    intro v z h
    rw [← eval_map]; exact (spec _ ⟨v,z,h,rfl⟩).2)
  have ho := triple_moment H.mass L D d (fun x hx => by
    rw [← hL x hx]; rcases (spec _ hx).1 with h|h|h <;> simp [h])
  rw [← hl' L D d hL] at ho
  apply H.avoid
  rw [he,← hl]
  rcases ho with h|h|h
  · rw [(mul_eq_zero.mp h).resolve_left hD]; simp
  · rw [mul_left_cancel₀ hD (h.trans (mul_one _).symm)]; simp
  rw [mul_left_cancel₀ hD h,two_smul,← add_assoc]; simp

end UniformCount.Columns
