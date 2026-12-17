module

public import CoprimeThirds.Binary

/-! Two rows above 0 and 1 determine the density of the multiples
of three. The zero difference is forbidden as soon as the second
row has a nonzero occupied label. -/

@[expose] public section
namespace CoprimeThirds.Rank
open Finset
open scoped Pointwise
noncomputable section

variable {p : ℕ} [NeZero p]

def ones (f : ZMod p → ℝ) := univ.filter fun x => f x = 1

lemma binary_mean {f : ZMod p → ℝ} (h : ∀ x, f x = 0 ∨ f x = 1) :
    (#(ones f) : ℝ) = p * mean f := by
  have hh : ∑ x, f x = (#(ones f) : ℝ) := by
    rw [← sum_filter_of_ne (p := fun x => f x = 1)
      (fun x _ hx => (h x).resolve_left hx)]
    exact (sum_congr rfl (g := fun _ => (1:ℝ)) (fun _ hx =>
      (mem_filter.mp hx).2)).trans (by simp [ones])
  rw [mean,ZMod.card,hh,mul_div_cancel₀]
  exact_mod_cast NeZero.ne p

lemma row_diff (hp : p.Prime) (X Y : Finset (ZMod p))
    (hc : #X + 2 * #Y = p + 2) (hx : 1 ≤ #X) (hy : 1 ≤ #Y)
    (h : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ Y → x = 0 ∧ y = 0) : #X = p := by
  by_cases h1 : #Y ≤ 1
  · omega
  obtain ⟨z,hz,hz'⟩ := exists_mem_ne (show 1 < #Y by omega) 0
  have hd : Disjoint X (Y - Y) := by
    apply disjoint_left.mpr
    intro x hx' hh
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hh
    have he := (h _ hx' _ hv (by rwa [sub_add_cancel])).1
    rw [he] at hx'
    exact hz' (h _ hx' _ hz (by rwa [zero_add])).2
  have hle := card_le_univ (X ∪ (Y - Y))
  rw [card_union_of_disjoint hd,ZMod.card] at hle
  have hn : Y.Nonempty := ⟨_,hz⟩
  have hk := ZMod.cauchy_davenport hp hn hn.neg
  rw [← sub_eq_add_neg,card_neg] at hk
  omega

end
end CoprimeThirds.Rank
