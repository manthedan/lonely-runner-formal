module

public import UniformCount.Carry
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith

/-! For a kernel of order p and a quotient cube of exponent p^k the
carry polynomial allows exact interpolation at every intermediate count. -/

public section
namespace UniformCount
open Finset

private theorem roots_degree {A : Type} [AddCommMonoid A] {p n : ℕ}
    {F : A → ZMod p} (hf : DiffDegree n F) (S : Finset (ZMod p)) :
    DiffDegree (S.card * n) (fun x => ∏ c ∈ S, (F x - c)) := by
  induction S using Finset.induction_on with
  | empty => simpa using (DiffDegree.const (A := A) 0 (1 : ZMod p))
  | @insert c S hc ih =>
    simp only [prod_insert hc, card_insert_of_notMem hc, Nat.succ_mul, add_comm (S.card * n)]
    exact (hf.sub (DiffDegree.const _ c)).mul ih

private theorem avoid_roots {p n r : ℕ} (hp : p.Prime) (k : ℕ) (hn : n = p^k)
    {A : Type} [AddCommMonoid A] (b : Fin r → A) (F : A → ZMod p)
    (hf : DiffDegree n F) (h0 : F 0 = 0) (v : Fin r → ZMod n × ZMod n × ZMod n)
    (S : Finset (ZMod p)) (hs : 0 ∉ S)
    (hr : 3 * (n - 1) + S.card * n < r) :
    ∃ t : Finset (Fin r), t.Nonempty ∧ ∑ i ∈ t, v i = 0 ∧ F (∑ i ∈ t, b i) ∉ S := by
  let : Fact p.Prime := ⟨hp⟩
  let V := ZMod n × ZMod n × ZMod n
  let l := AddMonoidHom.fst V A
  let l₁ := (AddMonoidHom.fst (ZMod n) (ZMod n × ZMod n)).comp l
  let u := (AddMonoidHom.snd (ZMod n) (ZMod n × ZMod n)).comp l
  let l₂ := (AddMonoidHom.fst (ZMod n) (ZMod n)).comp u
  let l₃ := (AddMonoidHom.snd (ZMod n) (ZMod n)).comp u
  have h := DiffDegree.zmod_zero k hn
  have hv := ((h.comp l₁).mul (h.comp l₂)).mul (h.comp l₃)
  have hd := hv.mul ((roots_degree hf S).comp (AddMonoidHom.snd V A))
  have hz := hd.alternating (fun i => (v i, b i)) univ
    (by rw [card_univ, Fintype.card_fin]; omega)
  by_contra! hfail
  rw [sum_eq_single (∅ : Finset (Fin r))] at hz
  · have hne : ∏ c ∈ S, ((0 : ZMod p) - c) ≠ 0 :=
      prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr (fun he => hs (he.symm ▸ hc))
    exact hne (by simpa [h0] using hz)
  · intro t _ ht
    simp only [l₁, l₂, l₃, u, l, V, AddMonoidHom.comp_apply, AddMonoidHom.fst_apply,
      AddMonoidHom.snd_apply, Prod.fst_sum, Prod.snd_sum]
    split_ifs with h₁ h₂ h₃
    · have hm := hfail t (ne_empty_iff_nonempty.mp ht) (by
        ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero] <;>
          assumption)
      rw [prod_eq_zero hm (sub_self _), mul_zero, mul_zero]
    all_goals simp
  · simp

theorem prime_count {p n r m : ℕ} (hp : p.Prime) (k : ℕ) (hn : n = p^k)
    {G : Type} [AddCommGroup G] (ι : ZMod p →+ G)
    (π : G →+ ZMod n × ZMod n × ZMod n) (hs : Function.Surjective π)
    (he : π.ker = ι.range) (a : Fin r → G)
    (hr : (m+2)*n ≤ r+2) : Success ι a m := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, inst, b, F, hf, h0, hmark⟩ := carry_polynomial hp k hn ι π hs he a
  let S := univ.filter fun c : ZMod p =>
    ∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c
  by_cases hz : HasNonemptyZeroSum a
  · exact Or.inl hz
  have hs0 : 0 ∉ S := by simpa [S, HasNonemptyZeroSum] using hz
  refine Or.inr ⟨S, ?_, fun _ hc => (mem_filter.mp hc).2⟩
  by_contra! hlt
  have hb : 3 * (n-1) + S.card * n < r := by
    have h := Nat.mul_le_mul_right n (show S.card + 1 ≤ m from hlt)
    rw [Nat.add_mul, Nat.one_mul] at h
    rw [Nat.add_mul] at hr
    have : 0 < n := hn ▸ pow_pos hp.pos _
    omega
  obtain ⟨t, ht, hv, hbad⟩ := avoid_roots hp k hn b F hf h0 (π ∘ a) S hs0 hb
  exact hbad (mem_filter.mpr ⟨mem_univ _, t, ht, hmark t hv⟩)

end UniformCount
