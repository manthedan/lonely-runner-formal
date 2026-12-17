module

public import RankThree.BooleanBinomial

/-! Weighted Boolean cancellation for linear labels. -/

public section
namespace RankThree
open Finset
variable {p : ℕ} [Fact p.Prime] {A ι κ : Type} [AddCommMonoid A]
  {d : ℕ} {f : A → ZMod p}

theorem DiffDegree.restrict_zero (hf : DiffDegree d f) (l : A →+ ZMod p) :
    DiffDegree (p - 1 + d) (fun x => if l x = 0 then f x else 0) := by
  have h := ((DiffDegree.zmod_zero 1 (pow_one p).symm).comp l).mul hf
  simpa only [ite_mul, one_mul, zero_mul] using h

theorem DiffDegree.restrict_zeros (hf : DiffDegree d f) (l : κ → A →+ ZMod p)
    (s : Finset κ) :
    DiffDegree (s.card * (p - 1) + d) (fun x => if ∀ i ∈ s, l i x = 0 then f x else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul, add_comm (s.card * _), add_assoc]
    simpa only [forall_mem_insert, ite_and] using (ih.restrict_zero (l i))

theorem plane_cancellation (a : ι → ZMod p) (b : ι → ZMod p) (c : ι → A)
    (S : Finset ι) (hf : DiffDegree d f) (hS : d + 2 * (p-1) < S.card) :
    ∑ t ∈ S.powerset, (-1 : ZMod p)^t.card *
      (if ∑ i ∈ t, a i = 0 ∧ ∑ i ∈ t, b i = 0 then f (∑ i ∈ t, c i) else 0) = 0 := by
  let L₁ := AddMonoidHom.fst (ZMod p) (ZMod p × A)
  let L₂ := (AddMonoidHom.fst (ZMod p) A).comp (AddMonoidHom.snd (ZMod p) (ZMod p × A))
  let L₃ := (AddMonoidHom.snd (ZMod p) A).comp (AddMonoidHom.snd (ZMod p) (ZMod p × A))
  have h := ((hf.comp L₃).restrict_zero L₂).restrict_zero L₁
  have hh := h.alternating (fun i => (a i, b i, c i)) S (by omega)
  simpa only [L₁, L₂, L₃, map_sum, AddMonoidHom.fst_apply, AddMonoidHom.snd_apply,
    AddMonoidHom.comp_apply, ite_and] using hh

theorem plane_choose (a b : ι → ZMod p) (c : ι → ℕ) (S : Finset ι)
    {j : ℕ} (hS : j + 2 * (p-1) < S.card) :
    ∑ t ∈ S.powerset, (-1 : ZMod p)^t.card *
      (if ∑ i ∈ t, a i = 0 ∧ ∑ i ∈ t, b i = 0
      then ((∑ i ∈ t, c i).choose j : ZMod p) else 0) = 0 :=
  plane_cancellation a b c S (DiffDegree.nat_choose j) hS

theorem plane_int_choose (a b : ι → ZMod p) (c : ι → ℤ) (S : Finset ι)
    {j : ℕ} (hS : j + 2 * (p-1) < S.card) :
    ∑ t ∈ S.powerset, (-1 : ZMod p)^t.card *
      (if ∑ i ∈ t, a i = 0 ∧ ∑ i ∈ t, b i = 0
      then ((Ring.choose (∑ i ∈ t, c i) j : ℤ) : ZMod p) else 0) = 0 :=
  plane_cancellation a b c S (DiffDegree.int_choose j) hS

end RankThree
