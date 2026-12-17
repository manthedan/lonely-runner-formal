module

public import OddCubes.UpperFamily
public import OddCubes.Primorial
public import OddCubes.CommonDivisor
public import OddCubes.Partition

/-! # Upper bound along odd degrees

The covering method of Eberhard and Mellon, Proposition 2.5. It suffices
to use a fixed finite set of primes once the target error is given.
-/

public section
open Finset Equiv Filter
namespace OddCubes

theorem upper_cover {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (h3 : 3 ∣ n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ∣ n) :
    gamma (Perm (Fin n)) ≤ n/6 +
      ((range n).filter fun x => ∀ p ∈ P, ¬p ∣ x).card + P.card + 1 := by
  classical
  obtain ⟨C,hC,hcard,hcover⟩ := selected_family n P
  have ex (p : ↥P) := common_divisor_subgroup (show 4 ≤ n by omega)
    (hp p p.property).1.two_le (hp p p.property).2
  choose H hH hdiv using ex
  let F := insert (alternatingGroup (Fin n)) (C ∪ univ.image H)
  have normal : NormalCover F := by
    constructor
    · intro K hk
      rcases mem_insert.mp hk with rfl | hk
      · exact alternating_proper hn
      rcases mem_union.mp hk with h | h
      · exact hC K h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hH i
    · intro σ
      have sub : Covered C σ → Covered F σ := by
        rintro ⟨K,hk,hg⟩
        exact ⟨K,mem_insert_of_mem (mem_union_left _ hk),hg⟩
      rcases partition_cases ho h3 σ with h | ⟨a,b,ha,hb,he,hparts⟩ | ⟨s,hs,hs',hs'',hd⟩
      · exact ⟨_,mem_insert_self ..,1,by simpa [Perm.mem_alternatingGroup] using h⟩
      · rcases selected_pair ha hb he (fun _ h => (hp _ h).2) with ha' | ⟨p,hp',hpa,hpb⟩
        · exact sub (hcover σ {a} (by rw [hparts]; simp) (by simpa using ha'))
        let i : ↥P := ⟨p,hp'⟩
        refine ⟨H i, mem_insert_of_mem (mem_union_right _ (mem_image_of_mem H (mem_univ i))),
          hdiv i σ ?_⟩
        intro x hx
        simp [hparts] at hx
        rcases hx with rfl | rfl
        · exact hpa
        · exact hpb
      · exact sub (hcover σ s hs (selected_three hs' hs'' hd))
  have le : gamma (Perm (Fin n)) ≤ F.card := Nat.sInf_le
    (show F.card ∈ {k : ℕ | ∃ D : Finset (Subgroup (Perm (Fin n))), NormalCover D ∧
      D.card = k} from ⟨F,normal,rfl⟩)
  have hi : (univ.image H).card ≤ P.card := card_image_le.trans (by simp)
  exact le.trans ((card_insert_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add (hcard.trans (selected_card ..)) hi)) _))

/-- Arbitrarily large odd degrees have covering ratio at most 1/6 + ε. -/
theorem upper_along_odd_degrees (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ (gamma (Perm (Fin n)) : ℝ) ≤ (1 / 6 + ε) * n := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hN,hn,ho,h3,P,hp,hsmall⟩ := sparse_degrees ε hε N
  refine ⟨n,hN,ho,?_⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr (upper_cover hn ho h3 P hp)
  push_cast at h
  have hd : ((n/6 : ℕ) : ℝ) * 6 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 6
  linarith

end OddCubes
