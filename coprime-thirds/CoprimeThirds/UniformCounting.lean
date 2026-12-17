module

public import CoprimeThirds.UniformInterface

/-! # Primitive triangles in three adapted parts

A prime can cause a collision only when the residues of all three vertices
coincide. For two diffuse parts this costs at most the square of the
weight. For two fixed parts the cost is charged to the load of their pair.
The enlarged cutoff handles primes for which all three parts are fixed.
-/

public section
namespace CoprimeThirds.Removal
open Finset SimpleGraph

variable {m B C d p : ℕ}
variable {S T U : Finset (ZMod m)} {x y z : ZMod m}

private def fiber (p : ℕ) (S : Finset (ZMod m)) (r : ℕ) :=
  S.filter fun x => x.val % p = r

private def collisions (p : ℕ) (S T U : Finset (ZMod m)) :=
  (range p).biUnion fun r => fiber p S r ×ˢ fiber p T r ×ˢ fiber p U r

private lemma mem_collisions (hp : 0 < p) (hx : x ∈ S) (hy : y ∈ T) (hz : z ∈ U)
    (h : Joint p x y z) : (x,y,z) ∈ collisions p S T U :=
  mem_biUnion.mpr ⟨y.val % p, mem_range.mpr (Nat.mod_lt _ hp), mem_product.mpr
    ⟨mem_filter.mpr ⟨hx,h.1⟩, mem_product.mpr ⟨mem_filter.mpr ⟨hy,rfl⟩,
      mem_filter.mpr ⟨hz,h.2.symm⟩⟩⟩⟩

private lemma fixed_residue (hx : x ∈ S) (hs : Fixed p S)
    {r : ℕ} (h : (fiber p S r).Nonempty) : x.val % p = r := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨hu,hr⟩ := mem_filter.mp hu
  exact (show x.val % p = u.val % p from hs _ hx _ hu).trans hr

private lemma fixed_no_collision (hx : x ∈ S) (hy : y ∈ T) (hz : z ∈ U)
    (hs : Fixed p S) (ht : Fixed p T) (hu : Fixed p U)
    (h : ¬ Joint p x y z) : collisions p S T U = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨a,b,c⟩ hmem
  obtain ⟨r,_,hmem⟩ := mem_biUnion.mp hmem
  obtain ⟨ha,hbc⟩ := mem_product.mp hmem
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  have hxr := fixed_residue hx hs ⟨a,ha⟩
  have hyr := fixed_residue hy ht ⟨b,hb⟩
  have hzr := fixed_residue hz hu ⟨c,hc⟩
  exact h ⟨hxr.trans hyr.symm,hyr.trans hzr.symm⟩

private noncomputable def volume (p : ℕ) (S T U : Finset (ZMod m)) : ℝ :=
  ∑ r ∈ range p, (#(fiber p S r) : ℝ) * #(fiber p T r) * #(fiber p U r)

private lemma collision_le (p : ℕ) (S T U : Finset (ZMod m)) :
    (#(collisions p S T U) : ℝ) ≤ volume p S T U := by
  refine (Nat.cast_le.mpr (card_biUnion_le (s := range p)
    (t := fun r => fiber p S r ×ˢ fiber p T r ×ˢ fiber p U r))).trans ?_
  simp only [card_product,Nat.cast_sum,Nat.cast_mul,volume,mul_assoc,le_refl]

private lemma volume_rotate (p : ℕ) (S T U : Finset (ZMod m)) :
    volume p S T U = volume p T U S := by
  apply sum_congr rfl
  intro r _
  ring

private lemma volume_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : ∀ r, (#(fiber p S r) : ℝ) ≤ u * #S)
    (ht : ∀ r, (#(fiber p T r) : ℝ) ≤ v * #T) :
    volume p S T U ≤ (u * v) * #S * #T * #U := by
  have h : ∑ r ∈ range p, (#(fiber p U r) : ℝ) ≤ #U := by
    rw [← Nat.cast_sum, Nat.cast_le]
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter U (range p) (fun x => x.val % p)]
    exact card_filter_le ..
  calc
    _ ≤ ∑ r ∈ range p, (u * #S) * (v * #T) * (#(fiber p U r) : ℝ) := by
      refine sum_le_sum fun r _ => ?_
      gcongr
      · exact hs r
      · exact ht r
    _ ≤ (u * #S) * (v * #T) * (#U : ℝ) := by rw [← mul_sum]; gcongr
    _ = _ := by ring

private lemma two_diffuse (hs : Diffuse p S) (ht : Diffuse p T) :
    volume p S T U ≤ weight p ^ 2 * #S * #T * #U := by
  rw [sq]
  exact volume_bound (weight_nonneg _) (weight_nonneg _) hs ht

private lemma one_diffuse (hs : Diffuse p S) :
    volume p S T U ≤ weight p * #S * #T * #U := by
  have h : ∀ r, (#(fiber p T r) : ℝ) ≤ 1 * #T := by
    intro r
    rw [one_mul]
    exact Nat.cast_le.mpr (card_filter_le ..)
  simpa using volume_bound (U := U) (weight_nonneg _) zero_le_one hs h

private noncomputable def cost (p : ℕ) (x y : ZMod m) : ℝ :=
  if x.val % p = y.val % p then weight p else 0

private noncomputable def budget (p : ℕ) (x y z : ZMod m) : ℝ :=
  weight p ^ 2 + cost p x y + cost p x z + cost p y z

private lemma cost_nonneg (p : ℕ) (x y : ZMod m) : 0 ≤ cost p x y := by
  unfold cost
  split
  · exact weight_nonneg _
  · exact le_rfl

private lemma budget_sq (p : ℕ) (x y z : ZMod m) : weight p ^ 2 ≤ budget p x y z := by
  unfold budget
  linarith [cost_nonneg p x y,cost_nonneg p x z,cost_nonneg p y z]

private lemma volume_of_two
    (h : (Diffuse p S ∧ Diffuse p T) ∨ (Diffuse p T ∧ Diffuse p U) ∨
      (Diffuse p U ∧ Diffuse p S)) :
    volume p S T U ≤ weight p ^ 2 * #S * #T * #U := by
  rcases h with ⟨hs,ht⟩ | ⟨ht,hu⟩ | ⟨hu,hs⟩
  · exact two_diffuse hs ht
  · rw [volume_rotate]
    exact (two_diffuse ht hu).trans_eq (by ring)
  · rw [volume_rotate, volume_rotate p T]
    exact (two_diffuse hu hs).trans_eq (by ring)

private lemma volume_of_one
    (h : Diffuse p S ∨ Diffuse p T ∨ Diffuse p U) :
    volume p S T U ≤ weight p * #S * #T * #U := by
  rcases h with hs | ht | hu
  · exact one_diffuse hs
  · rw [volume_rotate]
    exact (one_diffuse ht).trans_eq (by ring)
  · rw [volume_rotate, volume_rotate p T]
    exact (one_diffuse hu).trans_eq (by ring)

private lemma collision_budget (hd : d ∣ m) (hp : p ∈ Primes d)
    (hs : Adapted B S) (ht : Adapted B T) (hu : Adapted B U)
    (hx : x ∈ S) (hy : y ∈ T) (hz : z ∈ U)
    (hfixed : ∀ q ∈ Primes d, Fixed q S → q ≤ C) (hav : Avoid C d x y z) :
    (#(collisions p S T U) : ℝ) ≤ budget p x y z * #S * #T * #U := by
  have hsq := budget_sq p x y z
  rcases eq_empty_or_nonempty (collisions p S T U) with he | hne
  · have hb := (sq_nonneg (weight p)).trans hsq
    rw [he,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨⟨a,b,c⟩,hmem⟩ := hne
  obtain ⟨r,_,hmem⟩ := mem_biUnion.mp hmem
  obtain ⟨ha,hbc⟩ := mem_product.mp hmem
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  have hxr := fun h : Fixed p S => fixed_residue hx h ⟨a,ha⟩
  have hyr := fun h : Fixed p T => fixed_residue hy h ⟨b,hb⟩
  have hzr := fun h : Fixed p U => fixed_residue hz h ⟨c,hc⟩
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpm := (Nat.dvd_of_mem_primeFactors hp).trans hd
  have hxy : cost p x y ≤ budget p x y z := by
    unfold budget
    linarith [sq_nonneg (weight p),cost_nonneg p x z,cost_nonneg p y z]
  have hxz : cost p x z ≤ budget p x y z := by
    unfold budget
    linarith [sq_nonneg (weight p),cost_nonneg p x y,cost_nonneg p y z]
  have hyz : cost p y z ≤ budget p x y z := by
    unfold budget
    linarith [sq_nonneg (weight p),cost_nonneg p x y,cost_nonneg p x z]
  apply (collision_le p S T U).trans
  have h₂ := fun h => (volume_of_two (p:=p) (S:=S) (T:=T) (U:=U) h).trans
    (show weight p ^ 2 * #S * #T * #U ≤ budget p x y z * #S * #T * #U by gcongr)
  have h₁ := fun h (h' : weight p ≤ budget p x y z) =>
    (volume_of_one (p:=p) (S:=S) (T:=T) (U:=U) h).trans
      (show weight p * #S * #T * #U ≤ budget p x y z * #S * #T * #U by gcongr)
  rcases hs p hpr hpm with s | ⟨_,s⟩ <;>
    rcases ht p hpr hpm with t | ⟨_,t⟩ <;> rcases hu p hpr hpm with u | ⟨_,u⟩
  · exact (hav p hp (hfixed p hp s) ⟨(hxr s).trans (hyr t).symm,
      (hyr t).trans (hzr u).symm⟩).elim
  · exact h₁ (.inr (.inr u)) (by simpa [cost,hxr s,hyr t] using hxy)
  · exact h₁ (.inr (.inl t)) (by simpa [cost,hxr s,hzr u] using hxz)
  · exact h₂ (.inr (.inl ⟨t,u⟩))
  · exact h₁ (.inl s) (by simpa [cost,hyr t,hzr u] using hyz)
  · exact h₂ (.inr (.inr ⟨u,s⟩))
  · exact h₂ (.inl ⟨s,t⟩)
  · exact h₂ (.inl ⟨s,t⟩)

private lemma sum_cost (B d : ℕ) (x y : ZMod m) :
    ∑ p ∈ (Primes d).filter (fun p => B < p), cost p x y = load B d x y := by
  unfold cost load
  rw [← sum_filter,filter_filter]

private lemma small_prime (hd : d ∣ m) (hp : p ∈ Primes d) (hlt : p ≤ B)
    (hs : Adapted B S) : Fixed p S :=
  (hs p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hd)).resolve_right
    (fun h => hlt.not_gt h.1)

/-- Count primitive triangles in three uniform, dense, adapted parts.
The distinguished vertices supply the avoidance and load bounds. -/
lemma count_primitive [NeZero m] (hd : d ∣ m)
    (G : SimpleGraph (ZMod m)) [DecidableRel G.Adj]
    {a t : ℝ} (_ha : 0 < a) (_ht : 0 < t) (hat : 5*t ≤ (1-2*a)*a^3)
    (htail : ∑ p ∈ (Primes d).filter (fun p => B < p), weight p ^ 2 ≤ t)
    (hs : Adapted B S) (ht' : Adapted B T) (hu : Adapted B U)
    (hx : x ∈ S) (hy : y ∈ T) (hz : z ∈ U)
    (hfixed : ∀ p ∈ Primes d, Fixed p S → p ≤ C) (hav : Avoid C d x y z)
    (lxy : load B d x y ≤ t) (lxz : load B d x z ≤ t) (lyz : load B d y z ≤ t)
    (dxy : 2*a ≤ (G.edgeDensity S T : ℝ)) (rxy : G.IsUniform a S T)
    (dxz : 2*a ≤ (G.edgeDensity S U : ℝ)) (rxz : G.IsUniform a S U)
    (dyz : 2*a ≤ (G.edgeDensity T U : ℝ)) (ryz : G.IsUniform a T U) :
    t * #S * #T * #U ≤ (#(primTriangles d G) : ℝ) := by
  classical
  let F := (Primes d).filter fun p => B < p
  let bad := F.biUnion fun p => collisions p S T U
  have hsum : ∑ p ∈ F, budget p x y z ≤ 4*t := by
    simp only [F,budget,sum_add_distrib,sum_cost]
    linarith only [htail,lxy,lxz,lyz]
  have hbad : (#bad : ℝ) ≤ 4*t * #S * #T * #U := by
    calc
      _ ≤ ∑ p ∈ F, (#(collisions p S T U) : ℝ) := by
        rw [← Nat.cast_sum,Nat.cast_le]
        exact card_biUnion_le
      _ ≤ ∑ p ∈ F, budget p x y z * #S * #T * #U :=
        sum_le_sum fun p hp =>
          collision_budget hd (mem_filter.mp hp).1 hs ht' hu hx hy hz hfixed hav
      _ ≤ _ := by rw [← sum_mul,← sum_mul,← sum_mul]; gcongr
  let triangles := (S ×ˢ T ×ˢ U).filter fun (i,j,k) => G.Adj i j ∧ G.Adj i k ∧ G.Adj j k
  have hsub : triangles ⊆ primTriangles d G ∪ bad := by
    rintro ⟨i,j,k⟩ h
    obtain ⟨hijk,hadj⟩ := mem_filter.mp h
    obtain ⟨hi,hjk⟩ := mem_product.mp hijk
    obtain ⟨hj,hk⟩ := mem_product.mp hjk
    by_cases hpr : Primitive d i j k
    · apply mem_union_left
      simp only [primTriangles,mem_filter,mem_univ,true_and]
      exact ⟨hadj.1,hadj.2.1,hadj.2.2,hpr⟩
    unfold Primitive at hpr
    push Not at hpr
    obtain ⟨p,hp,hjoint⟩ := hpr
    have hmem := mem_collisions (Nat.prime_of_mem_primeFactors hp).pos hi hj hk hjoint
    have hlt : B < p := by
      by_contra! hle
      have fs := small_prime hd hp hle hs
      rw [fixed_no_collision hx hy hz fs (small_prime hd hp hle ht')
        (small_prime hd hp hle hu) (hav _ hp (hfixed _ hp fs))] at hmem
      exact notMem_empty _ hmem
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hlt⟩,hmem⟩)
  have htri : 5*t * #S * #T * #U ≤ (#triangles : ℝ) :=
    le_trans (by gcongr) (G.triangle_counting' dxy rxy dxz rxz dyz ryz)
  have hc := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le ..))
  rw [Nat.cast_add] at hc
  linarith only [htri,hc,hbad]

end CoprimeThirds.Removal
