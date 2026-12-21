module
public import DefectShifts
public section
namespace DefectShifts

theorem half_shift_six_exact :
    Exact {1,2,3,4,6,9} (half {2,3,4,6}) (3/22) ∧ (3:ℝ)/22 < 1/7 := by
  exact ⟨six, by norm_num⟩

theorem two_defect_beats_half :
    Exact {1,2,3,5} (pair 1 3 (1/12) (1/12)) (17/72) ∧
    Exact {1,2,3,5} (pair 1 3 0 0) (1/4) ∧
    Exact {1,2,3,5} (pair 1 3 0 (1/2)) (1/3) ∧
    Exact {1,2,3,5} (pair 1 3 (1/2) 0) (2/7) ∧
    Exact {1,2,3,5} (pair 1 3 (1/2) (1/2)) (1/4) ∧
    (17:ℝ)/72 < min (1/4) (min (1/3) (2/7)) := by
  exact ⟨moving,origin,third,first,both,by norm_num⟩

theorem other_half_smaller :
    Exact {1,2,3,5} (half {2,3}) (3/14) ∧ (3:ℝ)/14 < 17/72 := by
  exact ⟨other,by norm_num⟩

theorem one_defect_fold (V B : Finset ℕ) (u : ℕ) (hu : u ∈ V)
    (_hp : ∀ v ∈ V, 0 < v) (a r t : ℝ) (h : Good V (half B) r t) :
    ∃ s, Good V (fun v => half B v + if v = u then a else 0)
      (min r (1/2 - distZ a)) s := by
  exact foldAt V B u hu a _ t (fun v hv => (min_le_left _ _).trans (h v hv)) (min_le_right _ _)

theorem fold_quarter (V : Finset ℕ) (u : ℕ) (hu : u ∈ V)
    (hp : ∀ v ∈ V, 0 < v) (a r : ℝ)
    (h : ∀ B ⊆ V, ∃ t, Good V (half B) r t) :
    ∃ s, Good V (fun v => if v = u then a else 0) (min r (1/4)) s := by
  let b := a - round a
  have d : |b| ≤ 1/2 := abs_sub_round a
  obtain ⟨L,U⟩ := abs_le.mp d
  by_cases e : distZ a ≤ 1/4
  · obtain ⟨t,g⟩ := h ∅ (Finset.empty_subset _)
    obtain ⟨s,G⟩ := one_defect_fold V ∅ u hu hp a r t g
    refine ⟨s, fun v hv => ?_⟩
    have E := (min_le_min_left r (show (1:ℝ)/4 ≤ 1/2-distZ a by linarith)).trans (G v hv)
    simpa [half] using E
  · obtain ⟨t,g⟩ := h {u} (Finset.singleton_subset_iff.mpr hu)
    obtain ⟨s,G⟩ := one_defect_fold V {u} u hu hp (a-1/2) r t g
    have D : distZ (a-1/2) ≤ 1/4 := by
      change ¬ |b| ≤ 1/4 at e
      unfold b at *
      have H := lt_of_not_ge e
      rcases lt_abs.mp H with f|f
      · apply arc (round a) <;> linarith
      · apply arc (round a-1) <;> push_cast <;> linarith
    refine ⟨s, fun v hv => ?_⟩
    have E := (min_le_min_left r (show (1:ℝ)/4 ≤ 1/2-distZ (a-1/2) by linarith)).trans (G v hv)
    by_cases eq : v = u <;> simpa [half,eq,add_sub_cancel] using E

theorem consecutive_defect_sharp (k : ℕ) (hk : 0 < k) :
    Exact (Finset.Icc 1 k) (fun _ => 0) (1/((k:ℝ)+1)) := by
  constructor
  · intro t
    obtain ⟨v,l,u,h⟩ := Real.exists_nat_abs_mul_sub_round_le t hk
    exact ⟨v,Finset.mem_Icc.mpr ⟨l,u⟩, by rw [sub_zero]; exact h⟩
  · refine ⟨1/((k:ℝ)+1),fun v hv => ?_⟩
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp hv
    have L : (1:ℝ) ≤ v := by exact_mod_cast l
    have U : (v:ℝ) ≤ k := by exact_mod_cast u
    apply away _ _ 0 <;> norm_num <;> field_simp <;> linarith

theorem residue_survival_one_defect (V : Finset ℕ) (q : ℤ) (p : 6 ≤ q)
    (_card : (V.card : ℤ) + 1 = q) (nz : ∀ v ∈ V, 0 < (v:ℤ)%q)
    (inj : Set.InjOn (fun v : ℕ => (v:ℤ)%q) ↑V)
    (u : ℕ) (hu : u ∈ V) (a : ℝ) :
    ∃ t, Good V (fun v => if v = u then a else 0) (1/(q:ℝ)) t := by
  have P : 0 < q := by omega
  obtain ⟨r,h,g⟩ := oneGrid (c:=lane q a) p (nz u hu) (Int.emod_lt_of_pos _ P)
  refine ⟨(r:ℝ)/q, fun v hv => ?_⟩
  by_cases e : v = u
  · subst v; simpa using useFree q P u a r h
  · simp only [ite_eq_right e]
    exact fixedGrid v P (g _ (nz v hv) (Int.emod_lt_of_pos _ P) (fun E => e (inj hv hu E)))

theorem residue_survival_two_defect_even (V : Finset ℕ) (q : ℤ) (p : 7 ≤ q)
    (o : q%2 = 1) (_card : (V.card : ℤ) + 1 = q) (nz : ∀ v ∈ V, 0 < (v:ℤ)%q)
    (inj : Set.InjOn (fun v : ℕ => (v:ℤ)%q) ↑V)
    (u w : ℕ) (hu : u ∈ V) (hw : w ∈ V) (ne : u ≠ w) (a b : ℝ) :
    ∃ t, Good V (pair u w a b) (1/(q:ℝ)) t := by
  have P : 0 < q := by omega
  have U := Int.emod_lt_of_pos (u:ℤ) P
  have W := Int.emod_lt_of_pos (w:ℤ) P
  have diff : (u:ℤ)%q ≠ (w:ℤ)%q := fun E => ne (inj hu hw E)
  have go (r : ℤ) (A : Free q (u%q) (lane q a) r) (B : Free q (w%q) (lane q b) r)
      (h : ∀ v ∈ V, v ≠ u → v ≠ w → ¬ q ∣ ((v:ℤ)%q)*r) :
      Good V (pair u w a b) (1/(q:ℝ)) ((r:ℝ)/q) := by
    intro v hv
    by_cases e : v = u
    · subst v; simpa [pair] using useFree q P u a r A
    by_cases f : v = w
    · subst v; simpa [pair,e] using useFree q P w b r B
    simpa [pair,e,f] using fixedGrid v P (h v hv e f)
  by_contra! bad
  have fail (r : ℤ) (hr : r ∈ ([1,-1,2,-2,4,-4] : List ℤ)) :
      ¬ Free q (u%q) (lane q a) r ∨ ¬ Free q (w%q) (lane q b) r := by
    by_contra! H
    exact bad _ (go r H.1 H.2 (fun v hv _ _ =>
      unitsGrid p o (nz v hv) (Int.emod_lt_of_pos _ P) hr))
  obtain ⟨A,B⟩ := bothSpecial p o (nz u hu) U (nz w hw) W fail
  apply bad _ (go 3 (rescue p A) (rescue p B) ?_)
  intro v hv e f d
  have E : (v:ℤ)%q ≠ (u:ℤ)%q := fun h => e (inj hv hu h)
  have F : (v:ℤ)%q ≠ (w:ℤ)%q := fun h => f (inj hv hw h)
  obtain ⟨i,l,g,h⟩ := factor P (nz v hv) (Int.emod_lt_of_pos _ P) d (by omega)
  unfold Special at A B
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;> omega

theorem half_shift_reflection_iff (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v) (a : ℕ → ℝ)
    (s : ℝ) :
    (∀ t r : ℝ, Good V a r (s-t) ↔ Good V a r (s+t)) ↔
      ∀ v ∈ V, ∃ n : ℤ, 2*(a v - v*s) = n := by
  let b := fun v : ℕ => a v - v*s
  have E (t r : ℝ) : Good V a r (s+t) ↔ Good V b r t := by
    unfold Good b
    simp only [mul_add,sub_sub_eq_add_sub,add_comm]
  simp_rw [sub_eq_add_neg s, E]
  constructor
  · exact converse V hp b
  · intro h t r
    have D (v : ℕ) (hv : v ∈ V) : distZ (v*(-t)-b v) = distZ (v*t-b v) := by
      obtain ⟨n,hn⟩ := h v hv
      change 2*b v = n at hn
      rw [show (v:ℝ)*(-t)-b v = -(v*t-b v)-n by linarith, shift, mirror]
    exact ⟨fun g v hv => (D v hv) ▸ g v hv, fun g v hv => (D v hv).symm ▸ g v hv⟩

theorem half_coset_dictionary (V B : Finset ℕ) (ne : V.Nonempty)
    (hp : ∀ v ∈ V, 0 < v) (d : ℝ) :
    (∃ t, Good V (half B) ((1-d)/2) t) ↔
    ∃ n : ℕ → ℤ, (∀ v ∈ V, n v % 2 = if v ∈ B then 0 else 1) ∧
      ∀ u ∈ V, ∀ v ∈ V, |(v:ℝ)*n u - u*n v| ≤ d*(u+v) := by
  have P (v : ℕ) (h : v ∈ V) : (0:ℝ) < v := by exact_mod_cast hp v h
  constructor
  · rintro ⟨t,g⟩
    let m := fun v : ℕ => ⌊v*t-half B v⌋
    let n := fun v : ℕ => 2*m v + if v ∈ B then 2 else 1
    have H (v : ℕ) (hv : v ∈ V) : (n v:ℝ)-d ≤ 2*t*v ∧ 2*t*v ≤ n v+d := by
      have l : (m v:ℝ) ≤ v*t-half B v := Int.floor_le _
      have h : (v:ℝ)*t-half B v < m v+1 := Int.lt_floor_add_one _
      have A := (g v hv).trans (round_le _ (m v))
      have C := (g v hv).trans (round_le _ (m v+1))
      rw [abs_of_nonneg (sub_nonneg.mpr l)] at A
      rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr h)] at C
      by_cases e : v ∈ B <;> simp [n,half,e] at A C ⊢ <;> constructor <;> linarith
    refine ⟨n,fun v _ => ?_,fun u hu v hv => ?_⟩
    · unfold n; split <;> omega
    · obtain ⟨a,b⟩ := H u hu
      obtain ⟨c,e⟩ := H v hv
      exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_left b (P v hv).le,
        mul_le_mul_of_nonneg_left c (P u hu).le],
        by nlinarith [mul_le_mul_of_nonneg_left a (P v hv).le,
        mul_le_mul_of_nonneg_left e (P u hu).le]⟩
  · rintro ⟨n,h,H⟩
    let L := fun u : ℕ => ((n u:ℝ)-d)/u
    obtain ⟨u,hu,M⟩ := Finset.exists_max_image V L ne
    refine ⟨L u/2, fun v hv => ?_⟩
    have A := (div_le_iff₀ (P v hv)).mp (M v hv)
    have C : L u * v ≤ (n v:ℝ)+d := by
      rw [← le_div_iff₀ (P v hv)]
      apply (div_le_div_iff₀ (P u hu) (P v hv)).mpr
      linarith [(abs_le.mp (H u hu v hv)).2]
    obtain ⟨i,hi⟩ : ∃ i : ℤ, (n v:ℝ) = 2*i+1+2*half B v := by
      specialize h v hv
      by_cases e : v ∈ B
      · refine ⟨n v/2-1,?_⟩
        simp [e] at h
        have f : n v = 2*(n v/2-1)+2 := by omega
        have E : (n v:ℝ) = 2*((n v/2-1:ℤ):ℝ)+2 := by exact_mod_cast f
        simp only [half,ite_eq_left e]; linarith
      · refine ⟨n v/2,?_⟩
        simp [e] at h
        simp only [half,ite_eq_right e,mul_zero,add_zero]
        exact_mod_cast (show n v = 2*(n v/2)+1 by omega)
    apply away _ _ i <;> linarith

theorem cyclic_compression (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v)
    (a : ℕ → AddCircle (1:ℝ)) :
    (centers V 0).ncard ≤ (centers V a).ncard := by
  exact compress V hp a

theorem collision_count_minimality (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v)
    (a : ℕ → AddCircle (1:ℝ)) :
    effective V 0 ≤ effective V a := by
  exact minimumCount V hp a

theorem collision_bound (V : Finset ℕ) (ne : V.Nonempty) (hp : ∀ v ∈ V, 0 < v)
    (a : ℕ → ℝ) :
    ∃ r : ℝ, Exact V a r ∧
      1/(2 * effective V (fun v => ((a v/v:ℝ):AddCircle (1:ℝ)))) ≤ r := by
  obtain ⟨r,hr,H⟩ := peak V ne a
  have G := coverBound V hp a r hr H
  have P := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one G) hr
  exact ⟨r,H,(div_le_iff₀ P).mpr (by rwa [mul_comm])⟩

theorem fold_envelope (V B : Finset ℕ) (u : ℕ) (hu : u ∈ V)
    (hp : ∀ v ∈ V, 0 < v) (a : ℝ) :
    ∃ r s w : ℝ, Exact V (half B) r ∧ Exact V (slide B u (1/2)) s ∧
      Exact V (slide B u a) w ∧
      max (min r (1/2-distZ a)) (min s (distZ a)) ≤ w ∧
      min (1/4) (min r s) ≤ max (min r (1/2-distZ a)) (min s (distZ a)) := by
  obtain ⟨r,_,R⟩ := peak V ⟨u,hu⟩ (half B)
  obtain ⟨s,_,S⟩ := peak V ⟨u,hu⟩ (slide B u (1/2))
  obtain ⟨w,_,W⟩ := peak V ⟨u,hu⟩ (slide B u a)
  obtain ⟨t,h⟩ := R.2
  obtain ⟨y,g⟩ := one_defect_fold V B u hu hp a r t h
  obtain ⟨v,hv,f⟩ := W.1 y
  obtain ⟨z,G⟩ := S.2
  refine ⟨r,s,w,R,S,W,max_le ((g v hv).trans f) (slideBound V B u hu a s w z G W),?_⟩
  by_cases e : distZ a ≤ 1/4
  · exact le_max_of_le_left (le_min ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (by linarith)))
  · exact le_max_of_le_right (le_min ((min_le_right _ _).trans (min_le_right _ _))
      ((min_le_left _ _).trans (by linarith)))

theorem fold_half_level (V : Finset ℕ) (u : ℕ) (hu : u ∈ V)
    (hp : ∀ v ∈ V, 0 < v) (a : ℝ) :
    ∃ t, Good V (fun v => if v = u then a else 0) (min (halfLevel V) (1/4)) t := by
  apply fold_quarter V u hu hp
  intro B hB
  obtain ⟨r,_,H⟩ := peak V ⟨u,hu⟩ (half B)
  have l : halfLevel V ≤ r := by
    apply csInf_le _ (show r ∈ {s : ℝ | ∃ C ⊆ V, Exact V (half C) s} from ⟨B,hB,H⟩)
    refine ⟨0,?_⟩
    rintro s ⟨C,_,G⟩
    obtain ⟨v,_,g⟩ := G.1 0
    exact (abs_nonneg _).trans g
  obtain ⟨t,g⟩ := H.2
  exact ⟨t,fun v hv => l.trans (g v hv)⟩

theorem coordinate_minima (u : ℕ) (hu : u ∈ ({1,2,3,4,6,9} : Finset ℕ)) (a : ℝ) :
    Exact {1,2,3,4,6,9} (half ∅) (1/5) ∧
    (∃ t, Good {1,2,3,4,6,9} (slide ∅ u a) (1/5) t) ∧
    (∃ t, Good {1,2,3,4,6,9} (slide {2,3,4,6} u a) (3/22) t) := by
  let V : Finset ℕ := {1,2,3,4,6,9}
  have hp : ∀ v ∈ V, 0 < v := by decide
  have go (B : Finset ℕ) (d : ℝ) (hd : d ≤ 1/4) (e : Exact V (half B) d)
      (h : ∃ t, Good V (slide B u (1/2)) d t) : ∃ t, Good V (slide B u a) d t := by
    obtain ⟨r,s,w,R,S,W,l,g⟩ := fold_envelope V B u hu hp a
    obtain ⟨t,G⟩ := e.2
    obtain ⟨i,hi,I⟩ := R.1 t
    obtain ⟨z,Z⟩ := h
    obtain ⟨j,hj,J⟩ := S.1 z
    have D := (le_min hd (le_min ((G i hi).trans I) ((Z j hj).trans J))).trans (g.trans l)
    obtain ⟨y,Y⟩ := W.2
    exact ⟨y,fun v hv => D.trans (Y v hv)⟩
  exact ⟨sixOrigin,go _ _ (by norm_num) sixOrigin (originSingle u hu),
    go _ _ (by norm_num) six (failingSingle u hu)⟩
