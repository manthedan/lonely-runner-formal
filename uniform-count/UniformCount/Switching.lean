module

public import UniformCount.Shift
public import UniformCount.Marks
import Mathlib.Tactic.Abel

/-! Selecting arms at distinct positions, including empty arms. -/

@[expose] public section
namespace UniformCount
open Finset

structure Switch (I : Type) where
  left : Finset I
  right : Finset I

namespace Switch
variable {I J G V : Type} [DecidableEq I] [AddCommGroup G] [AddCommGroup V]
  {q m : ℕ}

def used (e : Switch I) := e.left ∪ e.right

def delta (a : I → G) (e : Switch I) := (∑ i ∈ e.right, a i) - ∑ i ∈ e.left, a i

def join (e f : Switch I) : Switch I := ⟨e.left ∪ f.left, e.right ∪ f.right⟩

theorem used_join (e f : Switch I) : (e.join f).used = e.used ∪ f.used := by
  simp only [used, join]
  ac_rfl

theorem delta_join (a : I → G) {e f : Switch I} (hd : Disjoint e.used f.used) :
    delta a (e.join f) = delta a e + delta a f := by
  have hl : Disjoint e.left f.left := hd.mono subset_union_left subset_union_left
  have hr : Disjoint e.right f.right := hd.mono subset_union_right subset_union_right
  simp only [delta, join, sum_union hl, sum_union hr]
  abel

/-- Reserve both arms of every exchange. A nonempty filler remains present
under every simultaneous switch. -/
theorem realize [Fintype J] (a : I → G) (E : J → Switch I)
    (hd : Pairwise (fun i j => Disjoint (E i).used (E j).used))
    (F : Finset I) (hn : F.Nonempty) (hf : ∀ j, Disjoint F (E j).used)
    (s : Finset J) :
    ∃ t : Finset I, t.Nonempty ∧ ∑ i ∈ t, a i =
      ((∑ i ∈ F, a i) + ∑ j, ∑ i ∈ (E j).left, a i) + ∑ j ∈ s, delta a (E j) := by
  classical
  let arm (j : J) := if j ∈ s then (E j).right else (E j).left
  have sub (j) : arm j ⊆ (E j).used := by
    unfold arm
    split
    · exact subset_union_right
    · exact subset_union_left
  have dis : (↑(univ : Finset J) : Set J).PairwiseDisjoint arm :=
    fun i _ j _ hij => (hd hij).mono (sub i) (sub j)
  have hF : Disjoint F (univ.biUnion arm) :=
    (disjoint_biUnion_right ..).mpr fun j _ => (hf j).mono_right (sub j)
  refine ⟨F ∪ univ.biUnion arm, hn.mono subset_union_left, ?_⟩
  rw [sum_union hF, sum_biUnion dis, add_assoc, ← univ_inter s, ← sum_ite_mem, ← sum_add_distrib]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s <;> simp [arm, hj, delta]

/-- Independent configurations with high-order kernel differences force
many marks as soon as the unswitched arms extend to a vector zero. -/
theorem many_marks (hm : 1 ≤ m) (a : I → G) {ι : ZMod q →+ G} {π : G →+ V}
    (he : π.ker = ι.range) (A : Finset (ZMod q))
    (ha : ∀ t : Finset I, t.Nonempty → ∀ c, ∑ i ∈ t, a i = ι c → c ∈ A)
    (E : Fin m → Switch I) (hd : Pairwise (fun i j => Disjoint (E i).used (E j).used))
    (hz : ∀ j, π (delta a (E j)) = 0)
    (ho : ∀ j, (m-1).factorial • delta a (E j) ≠ 0)
    (F : Finset I) (hn : F.Nonempty) (hf : ∀ j, Disjoint F (E j).used)
    (h0 : π ((∑ i ∈ F, a i) + ∑ j, ∑ i ∈ (E j).left, a i) = 0) : m ≤ A.card := by
  have lift (g : G) (hg : π g = 0) : ∃ c, ι c = g := by
    rwa [← AddMonoidHom.mem_ker, he, AddMonoidHom.mem_range] at hg
  obtain ⟨z, hbase⟩ := lift _ h0
  choose d hd' using fun j => lift _ (hz j)
  apply shift_growth hm d _ z A
  · intro s
    obtain ⟨t, ht, hv⟩ := realize a E hd F hn hf s
    apply ha t ht
    rw [map_add, hbase, map_sum]
    simpa only [hd'] using hv
  · intro j hj
    apply ho j
    rw [← hd', ← map_nsmul, hj, map_zero]

end Switch
end UniformCount
