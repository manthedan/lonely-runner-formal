module

public import UniformCount.LatticeCoordinates
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Put the moving lattice of Groups (3) in integer coordinates.
Work with the image of *all* integral counts landing in a kernel coset,
which need not be the n-fold multiple of the column lattice. -/

public section
namespace UniformCount.Columns
open Finset

variable {I G : Type} [Fintype I] [AddCommGroup G] {k n : ℕ}

theorem site_coordinates (y : I → Fin k → ℤ) (c : I → G)
    (H : AddSubgroup G) (hm : ∀ i, n • c i ∈ H)
    (hrel : ∀ z, eval y z = 0 → eval c z = 0) :
    ∃ (v : I → Fin k → ℤ) (χ : (Fin k → ℤ) →+ G)
      (g : (Fin k → ℤ) →+ (Fin k → ℤ)),
      (∀ i, g (v i) = n • y i) ∧ (∀ x, χ x ∈ H) ∧
      (∀ z, eval c z ∈ H → ∃ x, eval v z = n • x ∧ χ x = eval c z) ∧
      ∀ (t : I → ℝ) (x : Fin k → ℤ), (∀ j, ∑ i, t i * v i j = (x j:ℝ)) →
        ∃ z, eval c z = χ x ∧ ∀ j, ∑ i, n*t i * y i j = (eval y z j:ℝ) := by
  classical
  let U := H.comap (eval c)
  let Y := (eval y).comp U.subtype
  let C := (eval c).comp U.subtype
  let M := Y.range
  let p := Y.rangeRestrict
  have hp : p.ker ≤ C.ker := by
    intro z hz
    exact hrel z.val (congrArg Subtype.val (AddMonoidHom.mem_ker.mp hz))
  let f := p.liftOfSurjective Y.rangeRestrict_surjective ⟨C,hp⟩
  have hf (z : U) : f (p z) = C z := AddMonoidHom.liftOfRightInverse_comp_apply ..
  obtain ⟨e,d,hd⟩ := coordinates M
  let g := M.subtype.comp d
  have step (i : I) : n • y i ∈ M := by
    have h (z : I → Fin k → ℤ) : eval z (Pi.single i (n:ℤ)) = n • z i := by
      simp [eval,Pi.single_apply]
    have h' : eval c (Pi.single i (n:ℤ)) = n • c i := by simp [eval,Pi.single_apply,ite_smul]
    exact ⟨⟨Pi.single i (n:ℤ),show eval c _ ∈ H by rw [h']; exact hm i⟩,h y⟩
  let l (i) : M := ⟨n • y i,step i⟩
  let v i := e (l i)
  have hg (i) : g (v i) = n • y i := congrArg M.subtype (hd (l i))
  refine ⟨v,f.comp d,g,hg,fun x => ?_,fun z hz => ?_,fun t x hx => ?_⟩
  · obtain ⟨z,hz⟩ := Y.rangeRestrict_surjective (d x)
    rw [AddMonoidHom.comp_apply,← hz,hf]
    exact z.property
  · let a : U := ⟨z,hz⟩
    refine ⟨e (p a),?_,by rw [AddMonoidHom.comp_apply,hd,hf]; rfl⟩
    have he : eval l z = n • p a := by
      apply Subtype.ext
      change M.subtype (∑ i, z i • l i) = n • (∑ i, z i • y i)
      rw [map_sum,smul_sum]
      exact sum_congr rfl fun i _ => by
        rw [map_zsmul]
        exact smul_comm _ _ _
    change ∑ i, z i • e (l i) = _
    simp_rw [← map_zsmul,← map_sum]
    rw [← map_nsmul]
    exact congrArg e he
  obtain ⟨z,hz⟩ := Y.rangeRestrict_surjective (d x)
  refine ⟨z.val,by rw [AddMonoidHom.comp_apply,← hz,hf]; rfl,fun j => ?_⟩
  have hy : g x = eval y z.val := (congrArg M.subtype hz).symm
  have hh := transport g v t x hx j
  rw [hy] at hh
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro i _
  rw [hg,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  ring

end UniformCount.Columns
