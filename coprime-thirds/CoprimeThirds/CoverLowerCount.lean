module

public import CoprimeThirds.Types

/-! # Counting candidate three-part partitions

In each primitive projective type the product of the two short lengths
is at most the remaining length. Thus some part has size at most √n.
For an imprimitive type, fixing a block size b gives at most n choices
by indexing the singled-out length and the split of the remaining cycles.
-/

@[expose] public section
namespace CoprimeThirds.CoverLower
open Finset

variable {n : ℕ} {s : Multiset ℕ}

private lemma small_factor {x y : ℕ} (h : x*y ≤ n) : x ≤ n.sqrt ∨ y ≤ n.sqrt := by
  by_contra! h'
  have hle := Nat.mul_le_mul h'.1 h'.2
  exact (Nat.lt_succ_sqrt n).not_ge (hle.trans h)

lemma divisors_bound (n : ℕ) : #n.divisors ≤ 2*n.sqrt := by
  let B := Ioc 0 n.sqrt
  have hB : #B = n.sqrt := by simp [B]
  have hs : n.divisors ⊆ B ∪ B.image (n / ·) := by
    intro d hd
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hd
    have hn' := Nat.pos_of_ne_zero hn
    have hd' := Nat.pos_of_dvd_of_pos hd hn'
    rcases small_factor (Nat.mul_div_cancel' hd).le with h | h
    · exact mem_union.mpr (.inl (mem_Ioc.mpr ⟨hd',h⟩))
    exact mem_union.mpr (.inr (mem_image.mpr ⟨n/d,mem_Ioc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hn' hd) hd',h⟩,Nat.div_div_self hd hn⟩))
  exact (card_le_card hs).trans ((card_union_le ..).trans
    ((Nat.add_le_add_left card_image_le #B).trans (by rw [hB,two_mul])))

def small (n : ℕ) :=
  (Ioc 0 n.sqrt ×ˢ Ioc 0 n).image fun ij => ({ij.1,ij.2,n-ij.1-ij.2} : Multiset ℕ)

private lemma mem_small {x y z : ℕ} (hs : s.sum = n) (hp : ∀ i ∈ s, 0 < i)
    (he : s = {x,y,z}) (hx : x ≤ n.sqrt) : s ∈ small n := by
  subst s
  have hx' := hp x (by simp)
  have hy' := hp y (by simp)
  simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton] at hs
  apply mem_image.mpr
  refine ⟨(x,y),mem_product.mpr ⟨mem_Ioc.mpr ⟨hx',hx⟩,mem_Ioc.mpr ⟨hy',by omega⟩⟩,?_⟩
  change ({x,y,n-x-y} : Multiset ℕ) = _
  rw [show n-x-y=z by omega]

private lemma primitive_small (hs : s.sum = n) (hp : ∀ i ∈ s, 0 < i)
    (ht : PrimitiveThree n s) : s ∈ small n := by
  rcases ht with ⟨_,ho,he⟩ | ⟨q,hq,_,hn,he⟩ | ⟨q,a,b,hq,_,_,_,_,he⟩
  · exact mem_small hs hp he (Nat.le_sqrt.mpr ho.pos)
  · exact mem_small hs hp he (Nat.le_sqrt.mpr (by rw [hn]; exact pow_pos hq.pos 2))
  let u := (q^a-1)/(q-1)
  let v := (q^b-1)/(q-1)
  let w := (q^a-1)*(q^b-1)/(q-1)
  change s = {u,v,w} at he
  have huv : u*v ≤ w := by
    have h₁ := hq.one_lt
    apply (Nat.le_div_iff_mul_le (by omega : 0 < q-1)).mpr
    rw [mul_right_comm]
    exact Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_le_self _ _)
  have hw : w ≤ n := by
    rw [he] at hs
    simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton] at hs
    rw [← hs]
    exact (Nat.le_add_left w v).trans (Nat.le_add_left _ u)
  rcases small_factor (huv.trans hw) with hu|hv
  · exact mem_small hs hp he hu
  · exact mem_small hs hp (he.trans (Multiset.cons_swap _ _ _)) hv

def block (n b : ℕ) :=
  (Ioc 0 (n/b) ×ˢ Ioc 0 b).image fun ij =>
    let c := b*ij.1
    let u := (n-c)/b*ij.2
    ({c,u,n-c-u} : Multiset ℕ)

private lemma grouped_block (hs : s.sum = n) (hp : ∀ i ∈ s, 0 < i) (hn : n ≠ 0)
    (ht : Grouped n s) : s ∈ n.divisors.biUnion (block n) := by
  obtain ⟨c,u,v,b,he,hb,_,hbn,hbc,hu,_⟩ := ht
  subst s
  have hc := hp c (by simp)
  have hu' := hp u (by simp)
  simp only [Multiset.insert_eq_cons,Multiset.sum_cons,Multiset.sum_singleton] at hs
  let t := (n-c)/b
  have ht : t*b = n-c := Nat.div_mul_cancel (Nat.dvd_sub hbn hbc)
  have ht' : 0 < t := Nat.pos_of_dvd_of_pos hu hu'
  have hu'' : u/t ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ ht'
    rw [Nat.mul_div_cancel' hu,ht]
    omega
  refine mem_biUnion.mpr ⟨b,Nat.mem_divisors.mpr ⟨hbn,hn⟩,mem_image.mpr ⟨(c/b,u/t),?_,?_⟩⟩
  · exact mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hc hbc) (by omega),
      Nat.div_le_div_right (by omega)⟩,
      mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu' hu) ht',hu''⟩⟩
  · change ({b*(c/b),(n-b*(c/b))/b*(u/t),n-b*(c/b)-(n-b*(c/b))/b*(u/t)} : Multiset ℕ) = _
    rw [Nat.mul_div_cancel' hbc,show (n-c)/b*(u/t) = u from Nat.mul_div_cancel' hu,
      show n-c-u=v by omega]

def candidates (n : ℕ) := small n ∪ n.divisors.biUnion (block n)

lemma candidate_mem (hs : s.sum = n) (hp : ∀ i ∈ s, 0 < i) (hn : n ≠ 0)
    (ht : Grouped n s ∨ PrimitiveThree n s) : s ∈ candidates n :=
  mem_union.mpr (ht.symm.imp (primitive_small hs hp) (grouped_block hs hp hn))

lemma candidate_size (hm : s ∈ candidates n) : s.card = 3 := by
  rcases mem_union.mp hm with h|h
  · obtain ⟨a,_,rfl⟩ := mem_image.mp h
    simp
  · obtain ⟨b,_,h⟩ := mem_biUnion.mp h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    simp

lemma candidate_bound (n : ℕ) : #(candidates n) ≤ 3*n.sqrt*n := by
  have hs : #(small n) ≤ n.sqrt*n :=
    card_image_le.trans (by rw [card_product,Nat.card_Ioc,Nat.card_Ioc]; simp)
  have hb (b : ℕ) (hb : b ∈ n.divisors) : #(block n b) ≤ n :=
    card_image_le.trans (by
      rw [card_product,Nat.card_Ioc,Nat.card_Ioc,Nat.sub_zero,Nat.sub_zero,
        Nat.div_mul_cancel (Nat.mem_divisors.mp hb).1])
  have hu : #(n.divisors.biUnion (block n)) ≤ 2*n.sqrt*n := by
    apply card_biUnion_le.trans
    apply (sum_le_sum hb).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right n (divisors_bound n)
  apply (card_union_le ..).trans
  linarith

end CoprimeThirds.CoverLower
