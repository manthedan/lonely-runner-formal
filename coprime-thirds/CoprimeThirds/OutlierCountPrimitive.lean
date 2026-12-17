module

public import CoprimeThirds.Types

/-! # Primitive exceptions through a fixed part

For a projective partition, q divides n-1 and the third part is q-1
times the product of the other two. Given q and one part x, this
determines the companion part by a linear or a quadratic equation.
-/

@[expose] public section
namespace CoprimeThirds.CoverLower
open Finset
variable {n x y z u v w q : ℕ}

lemma three_positions (e : ({x,y,z} : Multiset ℕ) = {u,v,w}) :
    (x=u ∧ (y=v ∨ y=w)) ∨ (x=v ∧ (y=u ∨ y=w)) ∨ (x=w ∧ (y=u ∨ y=v)) := by
  have hx : x = u ∨ x = v ∨ x = w := by
    have hm : x ∈ ({u,v,w} : Multiset ℕ) := e ▸ (by simp)
    simpa using hm
  have rest {a b : ℕ} (he : ({x,y,z} : Multiset ℕ) = {x,a,b}) : y = a ∨ y = b := by
    have hy : y ∈ ({a,b} : Multiset ℕ) := (Multiset.cons_inj_right x).mp he ▸ (by simp)
    simpa using hy
  rcases hx with rfl|rfl|rfl
  · exact .inl ⟨rfl,rest e⟩
  · exact .inr (.inl ⟨rfl,rest (e.trans (Multiset.cons_swap _ _ _))⟩)
  · right
    right
    refine ⟨rfl,rest ?_⟩
    rw [e]
    exact (congrArg (Multiset.cons u) (Multiset.cons_swap _ _ _)).trans
      (Multiset.cons_swap _ _ _)

def projectiveQuadratic (n x q : ℕ) : Finset ℕ :=
  (Icc 0 (n-x)).filter fun y => y*(n-x-y) = x/(q-1)

private lemma quadratic_bound (n x q : ℕ) : #(projectiveQuadratic n x q) ≤ 2 := by
  rcases (projectiveQuadratic n x q).eq_empty_or_nonempty with h|⟨r,hr⟩
  · simp [h]
  have hs : projectiveQuadratic n x q ⊆ {r,n-x-r} := by
    intro t ht
    obtain ⟨hr,her⟩ := mem_filter.mp hr
    obtain ⟨ht,het⟩ := mem_filter.mp ht
    have hr' := (mem_Icc.mp hr).2
    have ht' := (mem_Icc.mp ht).2
    have he := her.trans het.symm
    rw [mem_insert,mem_singleton]
    generalize n-x = d at *
    zify [hr',ht'] at he ⊢
    have h : ((t:ℤ)-r) * (t-(d-r)) = 0 := by linarith
    simpa only [sub_eq_zero] using mul_eq_zero.mp h
  exact (card_le_card hs).trans ((card_insert_le ..).trans (by simp))

def projectiveOptions (n x q : ℕ) :=
  let t := (n-x)/(1+(q-1)*x)
  insert t (insert (n-x-t) (projectiveQuadratic n x q))

private lemma projective_bound (n x q : ℕ) : #(projectiveOptions n x q) ≤ 4 :=
  (card_insert_le ..).trans (by
    have h := quadratic_bound n x q
    have ht := card_insert_le (n-x-(n-x)/(1+(q-1)*x)) (projectiveQuadratic n x q)
    omega)

private lemma projective_mem (hs : x+y+z = n) (hq : 1 < q)
    (he : ({x,y,z} : Multiset ℕ) = {u,v,w}) (hw : w = (q-1)*u*v) :
    y ∈ projectiveOptions n x q := by
  have hsum : u+v+w = n := by
    have hh := congrArg Multiset.sum he
    simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton] at hh
    omega
  have short (t : ℕ) (hn : x+t+w = n) (h : w = (q-1)*x*t) (hy : y = t ∨ y = w) :
      y ∈ projectiveOptions n x q := by
    have heq : (n-x)/(1+(q-1)*x) = t := by
      apply Nat.div_eq_of_eq_mul_right (by positivity)
      rw [add_mul,one_mul,← h]
      omega
    simp only [projectiveOptions,heq,mem_insert]
    omega
  rcases three_positions he with ⟨h,hy⟩|⟨h,hy⟩|⟨h,hy⟩
  · subst u
    exact short _ hsum hw hy
  · subst v
    exact short _ (by omega) (by rw [hw,mul_right_comm]) hy
  · subst x
    have hd : w / (q-1) = u*v := Nat.div_eq_of_eq_mul_right (by omega) (by rw [hw,mul_assoc])
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by
       rw [hd]
       rcases hy with h|h
       · rw [h,show n-w-u=v by omega]
       · rw [h,show n-w-v=u by omega,mul_comm]⟩))

private lemma geom_dvd (q a : ℕ) : q-1 ∣ q^a-1 := by
  simpa using Nat.sub_dvd_pow_sub_pow q 1 a

private lemma projective_base {a : ℕ} (ha : 0 < a) (hq : 1 < q)
    (he : n = (q^a-1)/(q-1)) : q ∣ n-1 := by
  have hid : (q-1)*n = q^a-1 := by rw [he,Nat.mul_div_cancel' (geom_dvd q a)]
  have hp : 0 < q^a := pow_pos (by omega) _
  have he' : n-1 = q*n - q^a := by
    rw [Nat.sub_mul,one_mul] at hid
    have := Nat.le_mul_of_pos_left n (show 0 < q by omega)
    omega
  rw [he']
  exact Nat.dvd_sub (dvd_mul_right ..) (dvd_pow_self _ ha.ne')

def primitiveOptions (n x : ℕ) : Finset ℕ :=
  {1,(n-1)/2,n.sqrt-1,n.sqrt*(n.sqrt-1)} ∪
    (n-1).divisors.biUnion (projectiveOptions n x)

lemma primitiveOptions_bound (n x : ℕ) :
    #(primitiveOptions n x) ≤ 4 + #(n-1).divisors * 4 := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    exact (card_insert_le ..).trans (by simp)
  · apply card_biUnion_le.trans
    simpa using sum_le_sum (s := (n-1).divisors) (fun q _ => projective_bound n x q)

lemma primitiveOptions_mem (hn : 1 < n) (hs : x+y+z = n) (ht : PrimitiveThree n {x,y,z}) :
    y ∈ primitiveOptions n x := by
  rcases ht with ⟨_,_,he⟩|⟨p,_,_,hp,he⟩|⟨q,a,b,hq,ha,_,_,hnq,he⟩
  · apply mem_union_left
    have hy : y ∈ ({1,(n-1)/2,(n-1)/2} : Multiset ℕ) := he ▸ (by simp)
    simp at hy ⊢
    tauto
  · apply mem_union_left
    have hy : y ∈ ({1,p-1,p*(p-1)} : Multiset ℕ) := he ▸ (by simp)
    simp [hp,Nat.sqrt_eq'] at hy ⊢
    tauto
  · have hq' := hq.one_lt
    have hd := projective_base (by omega : 0 < a+b) hq' hnq
    refine mem_union_right _ (mem_biUnion.mpr ⟨q,Nat.mem_divisors.mpr ⟨hd,by omega⟩,
      projective_mem hs hq' he ?_⟩)
    apply Nat.div_eq_of_eq_mul_left (by omega)
    rw [Nat.mul_div_cancel' (geom_dvd q a),mul_assoc,Nat.div_mul_cancel (geom_dvd q b)]

end CoprimeThirds.CoverLower
