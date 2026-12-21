module
public import DefectShifts.Collision
public import Mathlib.MeasureTheory.Group.AddCircle

@[expose] public section
noncomputable section
namespace DefectShifts
open MeasureTheory Metric
local notation "T" => AddCircle (1:ℝ)

theorem circleLift (x : T) : ∃ t : ℝ, (t : T) = x :=
  QuotientAddGroup.mk_surjective x

theorem evalDist (v : ℕ) (a t : ℝ) :
    ‖v • (t:T) - (a:T)‖ = distZ (v*t-a) := by
  rw [← AddCircle.coe_nsmul,← AddCircle.coe_sub,nsmul_eq_mul,UnitAddCircle.norm_eq]
  rfl

theorem peak (V : Finset ℕ) (h : V.Nonempty) (a : ℕ → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ Exact V a r := by
  let f := fun (v : ℕ) (x : T) => ‖v • x - (a v:T)‖
  have C : Continuous (V.inf' h f) := Continuous.finset_inf' h
    (fun v _ => ((continuous_id.nsmul v).sub continuous_const).norm)
  obtain ⟨x,_,H⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty C.continuousOn
  obtain ⟨t,rfl⟩ := circleLift x
  refine ⟨V.inf' h f (t:T),?_,?_,t,?_⟩
  · rw [Finset.inf'_apply]
    exact Finset.le_inf' h _ (fun _ _ => norm_nonneg _)
  · intro s
    obtain ⟨v,hv,e⟩ := Finset.exists_mem_eq_inf' h (fun v => f v (s:T))
    refine ⟨v,hv,?_⟩
    rw [← evalDist,← show V.inf' h f (s:T) = ‖v • (s:T)-(a v:T)‖ by
      rw [Finset.inf'_apply]; exact e]
    exact H (Set.mem_univ _)
  · intro v hv
    rw [← evalDist, Finset.inf'_apply]
    exact Finset.inf'_le (fun i => f i (t:T)) hv

theorem coverBound (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v)
    (a : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (H : Exact V a r) :
    1 ≤ 2 * effective V (fun v => ((a v/v:ℝ):T)) * r := by
  classical
  let b : ℕ → T := fun v => ((a v/v:ℝ):T)
  let := (finiteC V hp b).fintype
  let F := fun x : ↥(centers V b) => closedBall x.val (r/(slow V b x:ℝ))
  have cover : closedBall (0:T) 1 ⊆ ⋃ x, F x := by
    intro y _
    obtain ⟨t,rfl⟩ := circleLift y
    obtain ⟨v,hv,h⟩ := H.1 t
    have P : (0:ℝ) < v := by exact_mod_cast hp v hv
    let z := (v:ℝ)*t-a v
    let d := (z-round z)/v
    have E : v • (((t-d:ℝ):T)-b v) = 0 := by
      unfold b
      rw [← AddCircle.coe_sub,← AddCircle.coe_nsmul,AddCircle.coe_eq_zero_iff]
      refine ⟨round z,?_⟩
      rw [zsmul_eq_mul,nsmul_eq_mul]
      unfold d z
      field_simp
      ring
    let x : ↥(centers V b) := ⟨((t-d:ℝ):T),v,hv,E⟩
    have M := Nat.sInf_le (s := {u : ℕ | u ∈ V ∧ u • (x.val-b u) = 0}) (m:=v) ⟨hv,E⟩
    change slow V b x ≤ v at M
    refine Set.mem_iUnion.mpr ⟨x,?_⟩
    change dist (t:T) ((t-d:ℝ):T) ≤ r/(slow V b x:ℝ)
    rw [dist_eq_norm,← AddCircle.coe_sub,sub_sub_cancel,UnitAddCircle.norm_eq]
    have L : (0:ℝ) < slow V b x := by exact_mod_cast hp _ (slowSpec x).1
    apply le_trans (round_le d 0)
    rw [Int.cast_zero,sub_zero,show |d| = distZ z / v by
      unfold d distZ; rw [abs_div,abs_of_pos P]]
    exact (div_le_div_of_nonneg_right h P.le).trans
      (div_le_div_of_nonneg_left hr L (by exact_mod_cast M))
  have G := (measureReal_mono (μ:=volume) cover).trans (measureReal_iUnion_fintype_le F)
  rw [measureReal_def,AddCircle.volume_closedBall] at G
  norm_num at G
  change 1 ≤ 2 * effective V b * r
  unfold effective
  rw [finsum_eq_sum_of_fintype,Finset.mul_sum,Finset.sum_mul]
  refine G.trans (Finset.sum_le_sum ?_)
  intro x _
  unfold F
  rw [measureReal_def,AddCircle.volume_closedBall,ENNReal.toReal_ofReal (by positivity)]
  exact (min_le_right _ _).trans (by apply le_of_eq; ring)

def slide (B : Finset ℕ) (u : ℕ) (a : ℝ) (v : ℕ) : ℝ :=
  half B v + if v = u then a else 0

def halfLevel (V : Finset ℕ) : ℝ :=
  sInf {r : ℝ | ∃ B ⊆ V, Exact V (half B) r}

theorem capDist (a : ℝ) : distZ (a-1/2) ≤ 1/2-distZ a := by
  obtain ⟨L,U⟩ := abs_le.mp (abs_sub_round a)
  unfold distZ
  rcases le_total (round a : ℝ) a with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    apply arc (round a) <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    apply arc (round a-1) <;> push_cast <;> linarith

theorem slideBound (V B : Finset ℕ) (u : ℕ) (hu : u ∈ V) (a s r t : ℝ)
    (h : Good V (slide B u (1/2)) s t) (H : Exact V (slide B u a) r) :
    min s (distZ a) ≤ r := by
  let x := (u:ℝ)*t-half B u
  let d := min s (distZ a)
  have G : d ≤ distZ (x-1/2) := by
    apply le_trans (min_le_left _ _)
    simpa [slide,x,sub_add_eq_sub_sub] using h u hu
  have D : d ≤ 1/2-distZ (a-1/2) := (min_le_right _ _).trans (by linarith [capDist a])
  have W : ∃ y, Good V (slide B u a) d y := by
    rcases forkDist _ _ _ G D with g|g
    · refine ⟨t, fun v hv => ?_⟩
      by_cases e : v = u
      · subst v
        rw [show x-1/2-(a-1/2) = x-a by ring] at g
        simpa [x,slide,sub_add_eq_sub_sub] using g
      · exact (min_le_left _ _).trans (by simpa [slide,e] using h v hv)
    · refine ⟨-t,fun v hv => ?_⟩
      rw [mul_neg]
      by_cases e : v = u
      · subst v
        rw [show x-1/2+(a-1/2) = x+a-((1:ℤ):ℝ) by norm_num;ring,shift] at g
        simp [slide]
        rw [show -(↑u*t) - (half B u+a) = -(↑u*t+a) - half B u by ring,halfMirror,
          show (u:ℝ)*t+a-half B u = x+a by unfold x; ring]
        exact g
      · simp only [slide,ite_eq_right e,add_zero,halfMirror]
        exact (min_le_left _ _).trans (by simpa [slide,e] using h v hv)
  obtain ⟨y,Y⟩ := W
  obtain ⟨v,hv,f⟩ := H.1 y
  exact (Y v hv).trans f

theorem sixOrigin : Exact {1,2,3,4,6,9} (half ∅) (1/5) := by
  constructor
  · intro t
    obtain ⟨lo, hi⟩ := abs_le.mp (abs_sub_round t)
    generalize hx : t - (round t : ℝ) = x at lo hi
    by_cases h0 : x ≤ -2/5
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h1 : x ≤ -4/15
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h2 : x ≤ -1/5
    · refine ⟨4, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h3 : x ≤ 1/5
    · refine ⟨1, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
    by_cases h4 : x ≤ 3/10
    · refine ⟨4, by decide, ?_⟩
      rw [period, hx]
      apply arc (1) <;> norm_num [half, pair] <;> linarith
    by_cases h5 : x ≤ 2/5
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (1) <;> norm_num [half, pair] <;> linarith
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (1) <;> norm_num [half, pair] <;> linarith
  · refine ⟨1/5, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (1) <;> norm_num [half, pair]
    · apply away _ _ (1) <;> norm_num [half, pair]

theorem originSingle (u : ℕ) (h : u ∈ ({1,2,3,4,6,9} : Finset ℕ)) :
    ∃ t, Good {1,2,3,4,6,9} (slide ∅ u (1/2)) (1/5) t := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1/5,fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · apply away _ _ (-1) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
  · refine ⟨2/5,fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
    · apply away _ _ (2) <;> norm_num [slide, half]
    · apply away _ _ (3) <;> norm_num [slide, half]
  · refine ⟨2/5,fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
    · apply away _ _ (2) <;> norm_num [slide, half]
    · apply away _ _ (3) <;> norm_num [slide, half]
  · refine ⟨1/4,fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
    · apply away _ _ (2) <;> norm_num [slide, half]
  · refine ⟨1/5,fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
  · refine ⟨1/5,fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]

theorem failingSingle (u : ℕ) (h : u ∈ ({1,2,3,4,6,9} : Finset ℕ)) :
    ∃ t, Good {1,2,3,4,6,9} (slide {2,3,4,6} u (1/2)) (3/22) t := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1/17,fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · apply away _ _ (-1) <;> norm_num [slide, half]
    · apply away _ _ (-1) <;> norm_num [slide, half]
    · apply away _ _ (-1) <;> norm_num [slide, half]
    · apply away _ _ (-1) <;> norm_num [slide, half]
    · apply away _ _ (-1) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
  · refine ⟨2/7,fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (-1) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
    · apply away _ _ (2) <;> norm_num [slide, half]
  · refine ⟨1/2,fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
    · apply away _ _ (2) <;> norm_num [slide, half]
    · apply away _ _ (4) <;> norm_num [slide, half]
  · refine ⟨3/8,fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
    · apply away _ _ (3) <;> norm_num [slide, half]
  · refine ⟨3/7,fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
    · apply away _ _ (3) <;> norm_num [slide, half]
  · refine ⟨1/3,fun v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (0) <;> norm_num [slide, half]
    · apply away _ _ (1) <;> norm_num [slide, half]
    · apply away _ _ (2) <;> norm_num [slide, half]
