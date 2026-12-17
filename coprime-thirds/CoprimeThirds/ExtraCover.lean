module

public import CoprimeThirds.AltOrdinary
public import CoprimeThirds.MultiplesAux

/-! # Covers using one extra subgroup

Choose one intransitive stabilizer for each selected size. Only partitions
whose proper sums all lie in the omitted set require an additional group.
At multiples of nine the four residue classes force all such cycles to
have lengths divisible by three.
-/

@[expose] public section
namespace CoprimeThirds
open Equiv Finset

def Avoids {n : ℕ} (A : Finset (ZMod n)) (s : Multiset ℕ) : Prop :=
  ∀ a ≤ s, 0 < a.sum → a.sum < n → (a.sum : ZMod n) ∈ A

theorem cover_omitting {n : ℕ} [NeZero n] (ho : Odd n) (hn : 4 ≤ n)
    {A : Finset (ZMod n)} (hs : Symmetric A) (hz : 0 ∉ A)
    {P : Subgroup (alternatingGroup (Fin n))} (hP : P ≠ ⊤)
    (h : ∀ σ : alternatingGroup (Fin n), Avoids A (σ : Perm (Fin n)).partition.parts →
      ∃ g : alternatingGroup (Fin n), g * σ * g⁻¹ ∈ P) :
    2 * gamma n + A.card ≤ n + 1 := by
  classical
  have hsets (k : ℕ) (hk : k ∈ selected A) :
      ∃ H : Subgroup (alternatingGroup (Fin n)), H ≠ ⊤ ∧
        ∀ σ : alternatingGroup (Fin n), ∀ a ≤ (σ : Perm (Fin n)).partition.parts,
          a.sum = k → ∃ g : alternatingGroup (Fin n), g * σ * g⁻¹ ∈ H := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hk).1
    exact alt_set hn h₁ (by omega)
  choose! K hK hkcover using hsets
  let C := insert P ((selected A).image K)
  have hC : NormalCover C := by
    constructor
    · intro H hH
      rcases mem_insert.mp hH with rfl | hH
      · exact hP
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hH
      exact hK k hk
    · intro σ
      let s := (σ : Perm (Fin n)).partition.parts
      by_cases hv : Avoids A s
      · exact ⟨P,mem_insert_self ..,h σ hv⟩
      unfold Avoids at hv
      push Not at hv
      obtain ⟨a,ha,hp,hl,hnot⟩ := hv
      have ht : s.sum = n := (σ : Perm (Fin n)).partition.parts_sum.trans (Fintype.card_fin _)
      obtain ⟨b,hb,hk⟩ := selected_part hs ht ha hp hl hnot
      exact ⟨K b.sum,mem_insert_of_mem (mem_image_of_mem K hk),hkcover _ hk σ b hb rfl⟩
  have hg : gamma n ≤ C.card := Nat.sInf_le ⟨C,hC,rfl⟩
  have hsize : C.card ≤ (selected A).card + 1 :=
    (card_insert_le P _).trans (Nat.add_le_add_right card_image_le _)
  have hcount := selected_count ho hs hz
  omega

private def residues : Finset (ZMod 9) := {1,3,6,8}

theorem nine_upper {n : ℕ} (ho : Odd n) (h9 : 9 ∣ n) :
    gamma n ≤ (5 * n + 9) / 18 := by
  have hn : 9 ≤ n := Nat.le_of_dvd ho.pos h9
  have : NeZero n := ⟨ho.pos.ne'⟩
  let f := ZMod.castHom h9 (ZMod 9)
  let A := univ.filter (fun x => f x ∈ residues)
  have hs : Symmetric A := by
    intro x hx
    have hr : ∀ i ∈ residues, -i ∈ residues := by decide
    exact mem_filter.mpr ⟨mem_univ _, by rw [map_neg]; exact hr _ (mem_filter.mp hx).2⟩
  have hz : 0 ∉ A := by
    simp only [A,mem_filter,map_zero,mem_univ,true_and]
    decide
  have ha : A.card = 4 * (n/9) := by
    rw [show A.card = residues.card * (n / 9) from card_cast_filter h9 residues]
    rw [show residues.card = 4 by decide]
  obtain ⟨P,hP,hc⟩ := alt_divisor (by omega : 4 ≤ n) (by decide : 2 ≤ 3)
    (by omega : 3 ∣ n) (by omega)
  suffices 2 * gamma n + A.card ≤ n + 1 by omega
  refine cover_omitting ho (by omega) hs hz hP ?_
  intro σ hv
  apply hc
  let s := (σ : Perm (Fin n)).partition.parts
  have ht : s.sum = n := (σ : Perm (Fin n)).partition.parts_sum.trans (Fintype.card_fin _)
  have hp : ∀ i ∈ s, 0 < i := fun i hi => (σ : Perm (Fin n)).partition.parts_pos hi
  intro x hx
  by_cases h : s = {n}
  · have : x = n := Multiset.mem_singleton.mp (h ▸ (show x ∈ s from hx))
    omega
  have h3 : 3 ≤ s.card := many_parts ho σ h
  obtain ⟨t,he⟩ := Multiset.exists_cons_of_mem (show x ∈ s from hx)
  rw [he, Multiset.card_cons] at h3
  obtain ⟨y,hy⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < t.card by omega)
  obtain ⟨u,he'⟩ := Multiset.exists_cons_of_mem hy
  rw [he', Multiset.card_cons] at h3
  obtain ⟨z,hz'⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < u.card by omega)
  obtain ⟨v,he''⟩ := Multiset.exists_cons_of_mem hz'
  rw [he,he',he''] at ht hp
  have hx' := hp x (by simp)
  have hy' := hp y (by simp)
  have hz'' := hp z (by simp)
  simp only [Multiset.sum_cons] at ht
  have hm (a : Multiset ℕ) (ha : a ≤ s) (h1 : 0 < a.sum) (h2 : a.sum < n) :
      (a.sum : ZMod 9) ∈ residues := by
    simpa only [map_natCast] using (mem_filter.mp (hv a ha h1 h2)).2
  have h1 : (x : ZMod 9) ∈ residues := by
    simpa using hm {x} (Multiset.singleton_le.mpr hx) (by simpa) (by simp; omega)
  have h2 : (y : ZMod 9) ∈ residues := by
    simpa using hm {y} (Multiset.singleton_le.mpr (by rw [he]; simp [hy])) (by simpa)
      (by simp; omega)
  have h12 : (x : ZMod 9) + y ∈ residues := by
    simpa using hm {x,y} (by rw [he]; exact Multiset.cons_le_cons _ (Multiset.singleton_le.mpr hy))
      (by simp; omega) (by simp; omega)
  have hr : ∀ i ∈ residues, ∀ j ∈ residues, i+j ∈ residues → 3 ∣ i.val := by decide
  have hd := hr _ h1 _ h2 h12
  rwa [ZMod.val_natCast,Nat.dvd_mod_iff (by decide : 3 ∣ 9)] at hd

end CoprimeThirds
