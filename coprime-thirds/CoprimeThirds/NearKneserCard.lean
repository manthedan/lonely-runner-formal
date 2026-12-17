module

public import CoprimeThirds.WaveThirdsPeriod
public import CoprimeThirds.NearKneserDefs

/-! # Occupied subcells of a fiber

Thickening a set by a subgroup contained in the kernel of a reduction
costs at least one full subgroup per occupied label. -/

@[expose] public section
namespace CoprimeThirds.Rank.Nine
open Finset Kneser
open scoped Pointwise

variable {n m k : ℕ} [NeZero n] [NeZero m] [NeZero k] {X H : Finset (ZMod n)}

def labels (hd : k ∣ n) (X : Finset (ZMod n)) :=
  X.image (ZMod.castHom hd (ZMod k))

lemma labels_cap (hd : 3*m ∣ n) (X : Finset (ZMod n)) :
    3*#X ≤ #(labels hd X)*(n/m) := by
  let f := ZMod.castHom hd (ZMod (3*m))
  have hcap (j : ZMod (3*m)) : #(X.filter fun x => f x = j) ≤ n/(3*m) := by
    rw [← card_cast_fiber hd j]
    exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have hz : #X ≤ #(labels hd X) * (n/(3*m)) := by
    have hh := sum_le_card_nsmul (labels hd X) (fun j => #(X.filter fun x => f x = j))
      (n/(3*m)) (fun j _ => hcap j)
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem
      (fun x hx => (show f x ∈ labels hd X from mem_image_of_mem f hx)),smul_eq_mul] at hh
    exact hh
  refine (Nat.mul_le_mul_left 3 hz).trans ?_
  rw [mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [mul_comm 3 m,← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

omit [NeZero n] [NeZero k] in
lemma thick_labels (hd : k ∣ n) (X : Finset (ZMod n))
    (hker : ∀ z ∈ H, ZMod.castHom hd (ZMod k) z = 0) :
    #(labels hd X)*#H ≤ #(X+H) := by
  let f := ZMod.castHom hd (ZMod k)
  have h (j : ZMod k) (hj : j ∈ labels hd X) :
      #H ≤ #((X+H).filter fun x => f x = j) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    apply card_le_card_of_injOn (x + ·) _ (add_right_injective x).injOn
    intro z hz
    refine mem_filter.mpr ⟨mem_add.mpr ⟨_,hx,_,hz,rfl⟩,?_⟩
    change f (x+z) = f x
    rw [map_add,hker _ hz,add_zero]
  have hh := sum_le_sum h
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at hh
  exact hh.trans (card_filter_le ..)

end CoprimeThirds.Rank.Nine
