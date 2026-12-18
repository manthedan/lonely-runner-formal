module

public import UniformCount.UniformSites
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A finite substitute for the full-rank subsequence argument.
All supports and all capacities rounded down to a fixed mesh share one
threshold. No compactness of the varying cyclic groups is required. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {m D : ℕ}

/-- A gridded capacity vector can have zero entries. Only positive slots
need to be assigned their true column in the finite projection. -/
theorem fixed_transfer (y : I → Fin 3 → ℤ) (w : I → ℝ) (hm : 1 ≤ m)
    (hD : 0 < D) (sel : Selection m) :
    ∃ N : ℕ, ∀ n ≥ N, (∀ i, 0 ≤ w i) → (m:ℝ)+2 < ∑ i, w i →
    ∀ (P G V W : Type) [DecidableEq P] [AddCommGroup G] [AddCommGroup V]
      [AddCommGroup W] (q : ℕ), m ≤ q → ∀ (a : P → G) (ι : ZMod q →+ G) (π : G →+ V),
      Function.Injective ι → π.ker = ι.range → (∀ v : V, n • v = 0) →
      ∀ A : Finset (ZMod q), A.card < m → 0 ∉ A →
      (∀ T : Finset P, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A) →
      ∀ C : I → Finset P, Pairwise (Function.onFun Disjoint C) →
      (∀ i, (n:ℝ)*w i ≤ (C i).card) →
      ∀ g : I → G, (∀ i, ∀ p ∈ C i, π (a p) = π (g i)) →
      (∀ i, Ready m a (C i) (g i)) →
      ∀ (F : V →+ W) (l : (Fin 3 → ℤ) →+ W), (∀ v ∈ F.ker, D • v = 0) →
      (∀ i, 0 < w i → F (π (g i)) = l (y i)) → False := by
  classical
  choose! N hN using fun (S : Finset I) (_ : Nonempty S) =>
    fixed_sites (fun i : S => y i) (fun i : S => w i) hm hD
  refine ⟨univ.sup N,?_⟩
  intro n hn hw hmass P G V W _ _ _ _ q hq a ι π hi he hv A hA h0 ha C hd hs g hg hr F l hF hl
  have mark (i : I) : ∃ c, ι c = n • g i := by
    have h : n • g i ∈ ι.range := by rw [← he,AddMonoidHom.mem_ker,map_nsmul,hv]
    exact h
  choose c hc using mark
  obtain ⟨S,hs',z,t,ht,ht',hbad⟩ := sel I y w hw hmass q hq c A hA h0
  obtain ⟨i,hi'⟩ := hs'
  have hsub : Pairwise (Function.onFun Disjoint (fun i : S => C i)) :=
    fun _ _ h => hd (fun e => h (Subtype.ext e))
  obtain ⟨d,hd',heq⟩ := hN S ⟨⟨i,hi'⟩⟩ n ((le_sup (f := N) (mem_univ S)).trans hn)
    P G V W q a ι π he hv A hA ha _ hsub (fun i => hs i)
    (fun i : S => g i) (fun i => hg i) (fun i => hr i) F l hF
    (fun i => hl i ((ht i).1.trans (ht i).2)) z t ht (by intro j; rw [eval_apply]; exact ht' j)
  have he' : ι (eval (fun i : S => c i) z) = ι d := by
    rw [heq,← eval_smul]
    change ι (∑ i : S, z i • c i) = ∑ i : S, z i • n • g i
    simp only [map_sum,map_zsmul,hc]
  change eval (fun i : S => c i) z ∉ A at hbad
  exact hbad ((hi he').symm ▸ hd')

theorem mesh (I : Type) [Fintype I] (ε : ℝ) (hε : 0 < ε) (X : ℕ) :
    ∃ (K : ℕ) (w : (I → Fin K) → I → ℝ),
    ∀ (n m : ℕ), 0 < n → ∀ C : I → ℕ, (∀ i, C i ≤ X*n) →
      (m+2+ε)*n < (∑ i, (C i : ℝ)) →
      ∃ u, (∀ i, 0 ≤ w u i) ∧ (m:ℝ)+2 < ∑ i, w u i ∧ ∀ i, (n:ℝ)*w u i ≤ C i := by
  obtain ⟨d,hd⟩ := exists_nat_gt ((Fintype.card I:ℝ)/ε)
  have hd' : 0 < (d:ℝ) := lt_of_le_of_lt (by positivity) hd
  refine ⟨d*X+1,fun u i => (u i).val / (d:ℝ),?_⟩
  intro n m hn C hc hlen
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let r (i : I) := (d:ℝ)*C i/n
  have hr (i) : 0 ≤ r i := by unfold r; positivity
  have hb (i) : ⌊r i⌋₊ < d*X+1 := by
    apply (Nat.floor_lt (hr i)).mpr
    have h : (C i:ℝ) ≤ (X:ℝ)*n := by exact_mod_cast hc i
    unfold r
    rw [div_lt_iff₀ hn']
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h hd'.le]
  let u (i) : Fin (d*X+1) := ⟨_,hb i⟩
  refine ⟨u,fun i => by positivity,?_,?_⟩
  · have hs : (d:ℝ)*(∑ i, (C i:ℝ))/n ≤ (∑ i, ((u i).val:ℝ)) + Fintype.card I := by
      rw [mul_sum,sum_div]
      apply (sum_le_sum (s := univ) (fun i _ => (Nat.lt_floor_add_one (r i)).le)).trans
      simp [sum_add_distrib,u]
    have hbig : (m+2+ε)*(d:ℝ) < (d:ℝ)*(∑ i, (C i:ℝ))/n := by
      rw [lt_div_iff₀ hn']
      linarith only [mul_lt_mul_of_pos_left hlen hd']
    rw [← sum_div,lt_div_iff₀ hd']
    linarith [(div_lt_iff₀ hε).mp hd]
  intro i
  have h := (le_div_iff₀ hn').mp (Nat.floor_le (hr i))
  rw [← mul_div_assoc,div_le_iff₀ hd']
  change (n:ℝ)*↑⌊r i⌋₊ ≤ _
  linarith

end UniformCount.Columns
