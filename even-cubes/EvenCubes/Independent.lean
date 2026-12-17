module

public import EvenCubes.Marking

/-! # The two populations in the local sieve (§2)

F contains all admitted residues and G contains those still avoiding
every selected prime. At the stopping time A misses G altogether. -/

@[expose] public section
namespace EvenCubes.Marking
open Finset

private theorem envelope (k : ℕ) :
    (101/132 : ℚ)^k - (79/132 : ℚ)^k ≤ 234/1000 := by
  by_cases h : k ≤ 5
  · interval_cases k <;> norm_num
  have h' : (101/132 : ℚ)^k ≤ (101/132 : ℚ)^6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith [show 0 ≤ (79/132 : ℚ)^k by positivity]

private theorem step {X Y x y q δ v : ℚ} (hq : 0 < q)
    (h : Y ≤ X) (hy : 0 ≤ Y) (hd : 6*δ ≤ q) (hv : 22*v + 11*δ ≤ 15*q)
    (h₁ : q*x = (δ+v)*X) (h₂ : q*y = v*Y) :
    x-y ≤ 101/132*X-79/132*Y := by
  apply le_of_mul_le_mul_left _ hq
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right hd (add_nonneg (hy.trans h) hy)]

variable {M d : ℕ} [NeZero M] {A F G : Finset (ZMod M)}

def NearbyTests (A : Finset (ZMod M)) : Prop :=
  ∀ x ∈ A, ∃ q : ℕ, q ∣ M ∧ q ∣ x.val ∧ 1 < q ∧ ∃ B D : Finset (ZMod q),
    Disjoint B D ∧ 6 * B.card ≤ q ∧ 22 * D.card + 11 * B.card ≤ 15*q ∧
    (∀ a ∈ D, IsUnit a) ∧ A ⊆ lift (B ∪ D)

private theorem extract (ha : NearbyTests A) (hf : A ⊆ F) (hg : G ⊆ F)
    (hF : Periodic F d) (hG : Periodic G d) (hc : ∀ x ∈ A ∩ G, d.Coprime x.val) :
    ∃ k : ℕ, (#A : ℚ) ≤ (101/132 : ℚ)^k * #F - (79/132 : ℚ)^k * #G := by
  induction G using Finset.strongInductionOn generalizing d F with
  | _ G ih =>
    rcases (A ∩ G).eq_empty_or_nonempty with h|⟨x,hx⟩
    · refine ⟨0,?_⟩
      have hn := (card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr h)).symm.trans_le
        (card_le_card (union_subset hf hg))
      simp only [pow_zero, one_mul, le_sub_iff_add_le]
      exact_mod_cast hn
    obtain ⟨q,hq,hqx,hgt,B,D,hdis,hb,hd,hu,hs⟩ := ha x (mem_inter.mp hx).1
    let : NeZero q := ⟨by omega⟩
    have hdq := (hc x hx).of_dvd_right hqx
    have unit (y : ZMod M) (h : y ∈ lift D) : q.Coprime y.val := by
      rw [Nat.coprime_comm, ← ZMod.isUnit_iff_coprime, ZMod.natCast_val]
      exact hu _ (mem_lift.mp h)
    have small : G ∩ lift D ⊂ G := by
      refine ⟨inter_subset_left,fun h => ?_⟩
      have := Nat.eq_one_of_dvd_coprimes (unit x (mem_inter.mp (h (mem_inter.mp hx).2)).2)
        (dvd_refl q) hqx
      omega
    have sub : G ∩ lift D ⊆ F ∩ lift (B ∪ D) := by
      intro y hy
      obtain ⟨hy,hy'⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨hg hy,mem_lift.mpr (mem_union_right _ (mem_lift.mp hy'))⟩
    have cop : ∀ y ∈ A ∩ (G ∩ lift D), (d*q).Coprime y.val := by
      intro y hy
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
      obtain ⟨h₂,h₃⟩ := mem_inter.mp h₂
      exact (hc y (mem_inter.mpr ⟨h₁,h₂⟩)).mul_left (unit y h₃)
    obtain ⟨k,hk⟩ := ih _ small (subset_inter hf hs) sub (hF.inter (periodic_lift hq _))
      (hG.inter (periodic_lift hq _)) cop
    refine ⟨k+1,hk.trans ?_⟩
    have hh : (79/132 : ℚ)^k * #G ≤ (101/132 : ℚ)^k * #F := by
      gcongr
      · norm_num
    rw [pow_succ,pow_succ, mul_comm _ (101/132 : ℚ),mul_comm _ (79/132 : ℚ),
      mul_assoc, mul_assoc (79/132 : ℚ)]
    apply step (q := q) (δ := B.card) (v := D.card) (by positivity) hh (by positivity)
      (by exact_mod_cast hb) (by exact_mod_cast hd)
    · rw [mul_left_comm, mul_left_comm _ ((101/132 : ℚ)^k), ← Nat.cast_add,
        ← card_union_of_disjoint hdis, ← Nat.cast_mul, ← Nat.cast_mul, periodic_count hF hq hdq]
    · rw [mul_left_comm, mul_left_comm _ ((79/132 : ℚ)^k), ← Nat.cast_mul,
        ← Nat.cast_mul, periodic_count hG hq hdq]

theorem NearbyTests.bound (ha : NearbyTests A) (hf : A ⊆ F)
    (hF : Periodic F d) (hc : ∀ x ∈ A, d.Coprime x.val) :
    1000 * #A ≤ 234 * #F := by
  obtain ⟨k,hk⟩ := extract ha hf (Subset.refl _) hF hF (fun _ h => hc _ (mem_inter.mp h).1)
  rw [← sub_mul] at hk
  have := hk.trans (mul_le_mul_of_nonneg_right (envelope k) (Nat.cast_nonneg _))
  exact_mod_cast (show 1000 * (#A : ℚ) ≤ 234 * #F by linarith)

end EvenCubes.Marking
