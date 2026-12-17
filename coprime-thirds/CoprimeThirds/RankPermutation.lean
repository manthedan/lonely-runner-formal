module

public import CoprimeThirds.RankBase

/-! # The permutation argument for rank rigidity
The matching of three copies of the same odd interval has constant
index sum. Its slack of at least one permits a test at every preceding
index when the sum of scores reaches the number of ranks.
-/

@[expose] public section
namespace CoprimeThirds.Rank
open Finset

variable {p : ℕ}

/-- The three permutations of ranks can be taken to be the identity,
a half-rotation, and the reversed even ranks followed by the reversed odd ranks. -/
lemma balanced (ho : Odd p) :
    ∃ s t : Equiv.Perm (Fin p), ∀ i, i.val + (s i).val + (t i).val = 3 * (p/2) := by
  rw [Nat.odd_iff] at ho
  let m := p/2
  have hp : p = 2*m+1 := by dsimp [m]; omega
  let f : Fin p → Fin p := fun i =>
    ⟨if i.val ≤ m then i.val+m else i.val-(m+1),by split <;> omega⟩
  let g : Fin p → Fin p := fun i =>
    ⟨if i.val ≤ m then 2*m-2*i.val else 4*m+1-2*i.val,by split <;> omega⟩
  have hf : Function.Injective f := by
    intro i j h
    have hh := congrArg Fin.val h
    dsimp only [f] at hh
    apply Fin.ext
    split_ifs at hh <;> omega
  have hg : Function.Injective g := by
    intro i j h
    have hh := congrArg Fin.val h
    dsimp only [g] at hh
    apply Fin.ext
    split_ifs at hh <;> omega
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩),
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,rfl⟩),?_⟩
  intro i
  change i.val + (f i).val + (g i).val = 3 * m
  dsimp only [f,g]
  split <;> omega

private lemma consecutive {f : Fin p → ℝ} (ha : Antitone f)
    (hstep : ∀ i j : Fin p, i.val+1 = j.val → f i ≤ f j) : Flat f := by
  cases p with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    have h : ∀ i, f i = f 0 := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        exact (le_antisymm (ha (Fin.le_def.mpr (Nat.le_succ i.val) : i.castSucc ≤ i.succ))
          (hstep i.castSucc i.succ rfl)).trans ih
    exact fun i j => (h i).trans (h j).symm

lemma ordinary {f g h : Fin p → ℝ} (h7 : 7 ≤ p) (ho : Odd p)
    (hf : Antitone f) (hg : Antitone g) (hh : Antitone h)
    (ha : Admissible f g h) :
    (∑ i, f i) + (∑ i, g i) + (∑ i, h i) ≤ (p:ℝ) ∧
    ((p:ℝ) ≤ (∑ i, f i) + (∑ i, g i) + (∑ i, h i) → Flat f ∧ Flat g ∧ Flat h) := by
  obtain ⟨s,t,he⟩ := balanced ho
  have hslack (i : Fin p) : p+1 ≤ i.val + (s i).val + (t i).val := by
    rw [he]; omega
  let F := fun i => f i + g (s i) + h (t i)
  have hle : ∀ i ∈ univ, F i ≤ 1 := fun i _ => ha i (s i) (t i) (by have := hslack i; omega)
  have hsum : (∑ i, F i) = (∑ i, f i) + (∑ i, g i) + (∑ i, h i) := by
    simp only [F,sum_add_distrib,Equiv.sum_comp]
  have hone : (∑ _i : Fin p, (1:ℝ)) = p := by simp
  refine ⟨by rw [← hsum,← hone]; exact sum_le_sum hle, fun hl => ?_⟩
  have ht (i : Fin p) : f i + g (s i) + h (t i) = 1 := by
    exact (sum_eq_sum_iff_of_le hle).mp
      (le_antisymm (sum_le_sum hle) (by rw [hone,hsum]; exact hl)) i (mem_univ _)
  refine ⟨consecutive hf ?_,consecutive hg ?_,consecutive hh ?_⟩
  · intro a b hab
    have := hslack b
    linarith only [ha a (s b) (t b) (by omega),ht b]
  · intro a b hab
    obtain ⟨i,rfl⟩ := s.surjective b
    have := hslack i
    linarith only [ha i a (t i) (by omega),ht i]
  · intro a b hab
    obtain ⟨i,rfl⟩ := t.surjective b
    have := hslack i
    linarith only [ha i (s i) a (by omega),ht i]

end CoprimeThirds.Rank
