module

public import UniformCount.UniqueFace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Duality for the image of an open box. Separating in the count space
also works when the columns have rank less than three. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

variable {w t u : I → ℝ} {z b : I → ℤ} {q : ℕ} {c : I → ZMod q}
  {A : Finset (ZMod q)} {S T : Finset I}

def OpenCounts (y : I → XYZ) (w r : I → ℝ) :=
  ∃ t : I → ℝ, (∀ i, 0 < t i ∧ t i < w i) ∧ ∀ l, ∑ i, t i*y i l = ∑ i, r i*y i l

theorem separate_counts {r : I → ℝ} (hw : ∀ i, 0 < w i) (h : ¬OpenCounts y w r) :
    ∃ F, Respects y F ∧ F ≠ 0 ∧ ∑ i, w i*max (F i) 0 ≤ ∑ i, r i*F i := by
  classical
  let U : Set (I → ℝ) := Set.univ.pi fun i => Set.Ioo 0 (w i)
  let V : Set (I → ℝ) := {t | ∀ l, ∑ i, t i*y i l = ∑ i, r i*y i l}
  have cv : Convex ℝ V := by
    intro t ht u hu a b _ _ e l
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,
      ← mul_sum,ht l,hu l]
    rw [← add_mul,e,one_mul]
  obtain ⟨f,v,hf,hv⟩ := geometric_hahn_banach_open (s := U)
    (convex_pi fun _ _ => convex_Ioo ..)
    (isOpen_set_pi (Set.finite_univ) fun _ _ => isOpen_Ioo) cv
    (Set.disjoint_left.mpr fun t ht he => h ⟨t,fun i => ht i (Set.mem_univ _),he⟩)
  let F (i : I) := f (Pi.single i 1)
  have eq (t : I → ℝ) : f t = ∑ i, t i*F i := by
    calc
      f t = f (∑ i, Pi.single i (t i)) := by rw [univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply sum_congr rfl
        intro i _
        have he : Pi.single i (t i) = t i • (Pi.single i 1 : I → ℝ) := by
          rw [← Pi.single_smul,smul_eq_mul,mul_one]
        rw [he,map_smul]; rfl
  have hr : v ≤ f r := hv _ fun _ => rfl
  refine ⟨F,?_,?_,?_⟩
  · intro t ht
    rw [← eq]
    by_contra hn
    let d := (v-f r-1)/f t
    have hh := hv (r+d • t) (fun l => by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,
        ← mul_sum,ht l,mul_zero,add_zero])
    rw [map_add,map_smul,smul_eq_mul,show d*f t = v-f r-1 from div_mul_cancel₀ _ hn] at hh
    linarith
  · intro hn
    have hh := (hf (fun i => w i/2) (fun i _ => ⟨half_pos (hw i),half_lt_self (hw i)⟩)).trans_le hr
    simp [eq,hn] at hh
  let b (i) := if 0 < F i then w i else 0
  have mem : b ∈ closure U := by
    rw [show U = _ from rfl,closure_pi_set]
    intro i _
    change b i ∈ closure (Set.Ioo 0 (w i))
    rw [closure_Ioo (hw i).ne]
    unfold b; split <;> simp [(hw i).le]
  have sub : closure U ⊆ {x | f x ≤ v} :=
    closure_minimal (fun x hx => (hf x hx).le) (isClosed_le f.continuous continuous_const)
  have le := (show f b ≤ v from sub mem).trans hr
  rw [eq,eq] at le
  apply le_trans _ le
  apply sum_le_sum
  intro i _
  unfold b
  split
  next h => rw [max_eq_left h.le]
  next h => rw [max_eq_right (le_of_not_gt h),zero_mul,mul_zero]

structure Cut (y : I → XYZ) (F : I → ℝ) : Prop where
  law : Respects y F
  ne : F ≠ 0
  pos : ∀ i, 0 ≤ F i

theorem separate_edge (hw : ∀ i, 0 < w i) (ht : ∀ i, 0 ≤ t i ∧ t i < w i)
    (h : ¬OpenCounts y w t) : ∃ F, Cut y F ∧ ∑ i, t i*F i = 0 := by
  obtain ⟨F,hf,hn,he⟩ := separate_counts hw h
  have le i : t i*F i ≤ w i*max (F i) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left ..) (ht i).1).trans
      (mul_le_mul_of_nonneg_right (ht i).2.le (le_max_right ..))
  have non i : F i ≤ 0 := by
    by_contra! e
    have big := sum_lt_sum (s := univ) (fun i _ => le i)
      ⟨i,mem_univ _,by rw [max_eq_left e.le]; exact mul_lt_mul_of_pos_right (ht i).2 e⟩
    exact he.not_gt big
  refine ⟨-F,⟨fun v hv => by simp only [Pi.neg_apply,mul_neg,sum_neg_distrib,hf v hv,neg_zero],
    neg_ne_zero.mpr hn,fun i => neg_nonneg.mpr (non i)⟩,?_⟩
  simp only [Pi.neg_apply,mul_neg,sum_neg_distrib,neg_eq_zero]
  simp_rw [max_eq_right (non _),mul_zero,sum_const_zero] at he
  exact le_antisymm (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (ht i).1 (non i)) he

variable {F : I → ℝ}

theorem Cut.at_zero (h : Cut y F) (ht : Witness y w t z) :
    (∑ m, t m*F m = 0) ↔ ∀ m, 0 < t m → F m = 0 := by
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (ht.1 i).1 (h.pos i))]
  constructor
  · exact fun e i hi => (mul_eq_zero.mp (e i (mem_univ _))).resolve_left hi.ne'
  intro e i _
  rcases (ht.1 i).1.eq_or_lt with hi|hi
  · rw [← hi,zero_mul]
  rw [e i hi,mul_zero]

theorem Cut.flat (h : Cut y F) (ap : Apart y) : Flat y (univ.filter fun m => F m = 0) :=
  h.law.flat h.ne ap (by simp)

theorem Tight.mixed (H : Tight y w c A) (ht : Witness y w t z) (hu : Witness y w u b)
    (hne : eval y z ≠ eval y b) {v : I → ℝ} (hv : ∀ i, 0 ≤ v i ∧ v i < w i)
    (h1 : ∀ i, 0 < t i → 0 < v i) (h2 : ∀ i, 0 < u i → 0 < v i) :
    OpenCounts y w v := by
  classical
  by_contra h
  obtain ⟨F,hF,hf⟩ := separate_edge (fun i => (H.hw i).1) hv h
  have van i (hi : 0 < v i) : F i = 0 :=
    (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun m _ =>
      mul_nonneg (hv m).1 (hF.pos m))).mp hf i (mem_univ _))).resolve_left hi.ne'
  exact hne (H.unique hF.law hF.ne hF.pos ht hu
    ((hF.at_zero ht).mpr fun i h => van _ (h1 i h)) ((hF.at_zero hu).mpr fun i h => van _ (h2 i h)))

theorem Tight.overlap (H : Tight y w c A)
    (bad : ∀ s g, Witness y w s g → ∃ i, s i ≤ 0)
    (ht : Witness y w t z) (hu : Witness y w u b) (hne : eval y z ≠ eval y b) :
    ∃ m, 0 < t m ∧ 0 < u m := by
  by_contra! he
  have h' : Witness y (w-t) u b := by
    refine ⟨fun i => ⟨(hu.1 i).1,fun e => ?_,(hu.1 i).2.2⟩,hu.2⟩
    have hh := le_of_not_gt fun h => e ((he i h).antisymm (hu.1 i).1)
    simpa [hh.antisymm (ht.1 i).1] using (hu.1 i).2.1 e
  have hv := ht.plus h'
  obtain ⟨s,hs,he⟩ := H.mixed ht hu hne (hv.lift (fun i => (H.hw i).1)).1
    (fun i hi => add_pos_of_nonneg_of_pos (hu.1 i).1 hi)
    (fun i hi => add_pos_of_pos_of_nonneg hi (ht.1 i).1)
  obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero ht.2.1.ne'
  obtain ⟨j,hj⟩ := bad s (b+z) ⟨fun m => ⟨(hs m).1.le,fun _ => (hs m).2,
    fun e => ((hs m).1.ne' e).elim⟩,sum_pos (fun m _ => (hs m).1) ⟨i,mem_univ _⟩,
    fun l => (he l).trans (hv.2.2 l)⟩
  exact hj.not_gt (hs j).1

end UniformCount.Columns
