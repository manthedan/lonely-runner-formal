module

public import CoprimeThirds.UniformEdges
public import CoprimeThirds.UniformCounting
public import CoprimeThirds.UniformTransfer

/-! # Uniform removal for primitive triples

We prove a prime-sensitive triangle removal lemma. A direct application
of ordinary triangle removal would make the deletion cost depend on the
cutoff. Instead we use the triangle counting lemma with a partition
refined to control every prime coordinate. Two diffuse coordinates cost
a summable square. With just one diffuse coordinate we charge the edge
between the two fixed ones. All three can be fixed only at a bounded
prime, by the lower bound on part sizes.
-/

@[expose] public section
namespace CoprimeThirds
namespace Removal

open Finset

/-- Uniform removal of triangles tested on prime coordinates in a cyclic group. -/
theorem graphRemoval : GraphRemoval := by
  classical
  intro e he
  let a := min (e/6) (1/4 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hae : 6*a ≤ e := by linarith [show a ≤ e/6 from min_le_left ..]
  have ha4 : a ≤ 1/4 := min_le_right ..
  have ha1 : a ≤ 1 := by linarith
  let t := (1-2*a)*a^3/5
  have ht : 0 < t := by
    have : 0 < 1-2*a := by linarith
    unfold t
    positivity
  obtain ⟨B,hB⟩ := tail_bound (a*t) (by positivity)
  obtain ⟨b,hb,hreg⟩ := regularity B a ha ha1
  refine ⟨⌈1/b⌉₊,t*b^3,by positivity,?_⟩
  intro m inst d hd G hg
  obtain ⟨P,hr,E,hE,hx⟩ := hreg m G
  obtain ⟨D,hD,hgood⟩ := cleaned_edges G P ha ht hd (hB d) hr E hE hx
  refine ⟨D,hD.trans (by gcongr),?_⟩
  intro x y z hxy hxz hyz hav
  by_contra! hn
  obtain ⟨⟨sx,ax⟩,⟨sy,ay⟩,lxy,dxy,rxy⟩ := hgood x y hxy hn.1
  obtain ⟨_,⟨sz,az⟩,lxz,dxz,rxz⟩ := hgood x z hxz hn.2.1
  obtain ⟨_,_,lyz,dyz,ryz⟩ := hgood y z hyz hn.2.2
  have hfixed : ∀ p ∈ Primes d, Fixed p (P.part x) → p ≤ ⌈1/b⌉₊ := by
    intro p hp hf
    have hf' := fixed_bound ((Nat.dvd_of_mem_primeFactors hp).trans hd) hf
    have hpm : (p:ℝ) * (b*m) ≤ m := (mul_le_mul_of_nonneg_left sx (by positivity)).trans hf'
    have hm := NeZero.pos m
    apply Nat.cast_le (α:=ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ hb]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ))
    rwa [mul_assoc,one_mul]
  have htail := (hB d).trans (mul_le_of_le_one_left ht.le ha1)
  apply hg.not_ge
  calc
    _ = t * (b*m) * (b*m) * (b*m) := by ring
    _ ≤ t * #(P.part x) * #(P.part y) * #(P.part z) := by gcongr
    _ ≤ _ := count_primitive hd G ha ht (by unfold t; linarith) htail ax ay az
      (P.mem_part_self.mpr (mem_univ x)) (P.mem_part_self.mpr (mem_univ y))
      (P.mem_part_self.mpr (mem_univ z)) hfixed hav lxy lxz lyz dxy rxy dxz rxz dyz ryz

end Removal

/-- Uniform primitive removal with three copies of the same symmetric set. -/
theorem uniformRemoval : UniformRemoval := Removal.transfer Removal.graphRemoval

end CoprimeThirds
