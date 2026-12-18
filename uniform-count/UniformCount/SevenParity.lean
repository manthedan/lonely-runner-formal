module

public import UniformCount.Barycentric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Seven nonzero parity classes cannot be represented by a totally
unimodular family in rank three. The three vectors with two odd
coordinates would have determinant of absolute value two. -/

@[expose] public section
namespace UniformCount.Columns.Tetra
open Finset SiteFrame

def unit (i : Fin 3) : XYZ := Pi.single i 1

theorem ratio {x y a b : ℤ}
    (hx : |x| = 1) (hy : |y| = 1) (ha : |a| = 1) (hb : |b| = 1)
    (he : |x*b-y*a| ≤ 1) : x*b = y*a := by
  have l : |x*b| = 1 := by rw [abs_mul,hx,hb,mul_one]
  have r : |y*a| = 1 := by rw [abs_mul,hy,ha,mul_one]
  rw [abs_eq (by decide)] at l r
  rw [abs_le] at he
  omega

theorem bad_triple (P : XYZ → Prop)
    (ht : ∀ x, P x → ∀ y, P y → ∀ z, P z → |triple x y z| ≤ 1)
    (he : ∀ i, P (unit i))
    (hp : ∀ u : Fin 3 → ZMod 2, ∃ x, P x ∧ ∀ i, |x i| = if u i = 0 then 0 else 1) :
    False := by
  obtain ⟨t,pt,et⟩ := hp ![1,1,1]
  obtain ⟨x,px,ex⟩ := hp ![0,1,1]
  obtain ⟨y,py,ey⟩ := hp ![1,0,1]
  obtain ⟨z,pz,ez⟩ := hp ![1,1,0]
  have x0 : x 0 = 0 := by simpa using ex 0
  have y1 : y 1 = 0 := by simpa using ey 1
  have z2 : z 2 = 0 := by simpa using ez 2
  have a : x 1*t 2 = x 2*t 1 := ratio (by simpa using ex 1) (by simpa using ex 2)
    (by simpa using et 1) (by simpa using et 2)
    (by simpa [triple_formula,unit,Pi.single_apply] using ht x px t pt _ (he 0))
  have b : y 2*t 0 = y 0*t 2 := ratio (by simpa using ey 2) (by simpa using ey 0)
    (by simpa using et 2) (by simpa using et 0)
    (by simpa [triple_formula,unit,Pi.single_apply] using ht y py t pt _ (he 1))
  have d : z 0*t 1 = z 1*t 0 := ratio (by simpa using ez 0) (by simpa using ez 1)
    (by simpa using et 0) (by simpa using et 1)
    (by simpa [triple_formula,unit,Pi.single_apply] using ht z pz t pt _ (he 2))
  have nz i : t i ≠ 0 := by
    have h : |t i| = 1 := by
      fin_cases i
      · simpa using et 0
      · simpa using et 1
      simpa using et 2
    intro e; simp [e] at h
  have e : x 1*y 2*z 0 = x 2*y 0*z 1 := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (nz 0) (nz 1)) (nz 2))
    calc
      _ = (x 1*t 2)*(y 2*t 0)*(z 0*t 1) := by ring
      _ = _ := by rw [a,b,d]; ring
  have eq : triple x y z = 2*(x 2*y 0*z 1) := by
    rw [triple_formula,x0,y1,z2]; linarith
  have h := ht x px y py z pz
  rw [eq,abs_mul,abs_mul,abs_mul,show |x 2| = 1 by simpa using ex 2,
    show |y 0| = 1 by simpa using ey 0,show |z 1| = 1 by simpa using ez 1] at h
  norm_num at h

theorem eval_triple (b : Basis3) (x y z : XYZ) :
    triple (eval b x) (eval b y) (eval b z) = det b * triple x y z := by
  simp only [det,triple_formula,eval_apply,Fin.sum_univ_three]
  ring

theorem unit_eval (b : Basis3) (i) : eval b (unit i) = b i := by
  simp [unit,eval,Pi.single_apply]

end UniformCount.Columns.Tetra
