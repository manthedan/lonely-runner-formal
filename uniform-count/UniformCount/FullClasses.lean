module

public import UniformCount.FullFibre
public import UniformCount.LiftConcentration
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A used class must be concentrated. After splitting the concentrated
classes into constant lifts, every sufficiently interior formal mark on
the selected support is therefore an actual mark. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J P G V : Type} [Fintype I] [Fintype J] [Nonempty I]
  [DecidableEq P] [AddCommGroup G] [AddCommGroup V] {q m D n : ℕ}

def Ready (m : ℕ) (a : P → G) (C : Finset P) (g : G) :=
  (∃ W ⊆ C, C.card ≤ W.card + 2*m ∧
    ∀ i ∈ W, ∀ j ∈ W, (m-1).factorial • a i = (m-1).factorial • a j) →
    ∀ i ∈ C, a i = g

theorem actual (hm : 1 ≤ m) (a : P → G) (ι : ZMod q →+ G) (π : G →+ V)
    (he : π.ker = ι.range) (A : Finset (ZMod q)) (hA : A.card < m)
    (ha : ∀ T : Finset P, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A)
    (C : I → Finset P) (hd : Pairwise (Function.onFun Disjoint C))
    (g : I → G) (hv : ∀ i, ∀ p ∈ C i, π (a p) = π (g i))
    (hr : ∀ i, Ready m a (C i) (g i))
    (u : I → ℤ) (hs : ∀ i, m < u i ∧ u i + m ≤ (C i).card)
    (hz : π (eval g u) = 0) : ∃ c ∈ A, ι c = eval g u := by
  classical
  let d (_ : Unit) (i) := (u i).toNat
  obtain ⟨E,_,_,hne,hval⟩ := allocate C hd d (by
    intro i; simp only [Fintype.sum_unique,d]; have := hs i; omega)
  have ht {W : Type} [AddCommGroup W] (b : P → W) (c : I → W)
      (h : ∀ i, ∀ p ∈ C i, b p = c i) : ∑ p ∈ E (), b p = eval c u := by
    rw [hval b c h]
    change (∑ i, (u i).toNat • c i) = ∑ i, u i • c i
    exact sum_congr rfl (fun i _ => by rw [← natCast_zsmul,Int.toNat_of_nonneg (by have := hs i; omega)])
  have hzero := (ht (π ∘ a) (π ∘ g) hv).trans (show eval (π ∘ g) u = 0 by
    change π (∑ i, u i • g i) = 0 at hz
    rw [map_sum] at hz
    simpa only [eval,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Function.comp_apply,map_zsmul] using hz)
  have common (i) : ∀ p ∈ C i, a p = g i := by
    have hcard : (E () ∩ C i).card = (u i).toNat := by
      let b (p) : ℤ := if p ∈ C i then 1 else 0
      let c (j) : ℤ := if j = i then 1 else 0
      have h := hval b c (by
        intro j p hp
        by_cases he : j = i
        · subst j; simp [b,c,hp]
        simp [b,c,he,disjoint_left.mp (hd he) hp]) ()
      simp [b,c,d,mul_ite] at h; omega
    apply hr i
    have := hs i
    exact lift_concentration hm a π he A hA ha (C i) (π (g i)) (hv i) (E ()) hzero
      (by omega) (by omega)
  obtain ⟨i⟩ := ‹Nonempty I›
  have hit : (∑ p ∈ E (), a p) ∈ ι.range := by
    rw [← he,AddMonoidHom.mem_ker,map_sum]; exact hzero
  obtain ⟨c,hc⟩ := hit
  exact ⟨c,ha _ (hne () ⟨i,by unfold d; have := hs i; omega⟩) _ hc.symm,
    hc.trans (ht a g common)⟩

theorem class_site (y : I → J → ℤ) (hm : 1 ≤ m) (hD : 0 < D) :
    ∃ R : ℕ, ∀ (P G V W : Type) [DecidableEq P] [AddCommGroup G] [AddCommGroup V]
      [AddCommGroup W] (q n : ℕ) (a : P → G) (ι : ZMod q →+ G) (π : G →+ V),
      π.ker = ι.range → (∀ v : V, n • v = 0) →
      ∀ A : Finset (ZMod q), A.card < m →
      (∀ T : Finset P, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A) →
      ∀ C : I → Finset P, Pairwise (Function.onFun Disjoint C) →
      ∀ g : I → G, (∀ i, ∀ p ∈ C i, π (a p) = π (g i)) →
      (∀ i, Ready m a (C i) (g i)) →
      ∀ (F : V →+ W) (l : (J → ℤ) →+ W), (∀ v ∈ F.ker, D • v = 0) →
      (∀ i, F (π (g i)) = l (y i)) →
      ∀ (z : I → ℤ) (t : I → ℝ), (∀ j, ∑ i, t i * y i j = (eval y z j : ℝ)) →
      (∀ i, (R:ℝ) < n*t i ∧ n*t i + R ≤ (C i).card) →
      ∃ c ∈ A, ι c = n • eval g z := by
  obtain ⟨R,hR⟩ := full_fibre y hm hD
  refine ⟨R+m,?_⟩
  intro P G V W _ _ _ _ q n a ι π he hn A hA ha C hd g hv hr F l hF hl z t ht hs
  classical
  rw [← map_nsmul]
  apply mem_image.mp
  apply hR G V g π (A.image ι) (lt_of_le_of_lt card_image_le hA) _ _ (fun i => n*t i)
  · rw [map_nsmul,map_nsmul,hn]
  · intro j
    rw [map_nsmul,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,← ht,mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc ..
  · intro u hu hz
    apply mem_image.mpr
    apply actual hm a ι π he A hA ha C hd g hv hr _ _ hz
    intro i
    have h := hs i
    push_cast at h
    have h' := abs_le.mp (hu i)
    have hu' : (m:ℝ) < u i ∧ (u i:ℝ) + m ≤ (C i).card := by constructor <;> linarith
    exact_mod_cast hu'
  intro k hk
  apply hF
  change F (π (∑ i, k i • g i)) = 0
  rw [← map_zero l,← hk]
  change _ = l (∑ i, k i • y i)
  simp only [map_sum,map_zsmul,hl]

end UniformCount.Columns
