module

public import UniformCount.TetraGrid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! All four residue coordinates are faithful, so their least positive
steps coincide. An opposite pair on a generating row stays opposite
on the entire group. -/

@[expose] public section
namespace UniformCount.Columns.Tetra
open Finset

variable {B : AddSubgroup Coeff} {D : ℤ} {a b : Coeff} {i j : Fin 4}

structure Least (B : AddSubgroup Coeff) (i : Fin 4) (a : Coeff) : Prop where
  mem : a ∈ B
  pos : 0 < a i
  small : ∀ b ∈ B, 0 < b i → a i ≤ b i

theorem Balanced.least (H : Balanced B D) (i) : ∃ a, Least B i a := by
  classical
  have ex : ∃ n : ℕ, ∃ a ∈ B, 0 < a i ∧ (a i).toNat = n := by
    refine ⟨_,_,H.multiple (fun _ => 1),?_,rfl⟩
    rw [Pi.smul_apply,smul_eq_mul,mul_one]
    exact H.pos
  obtain ⟨a,ha,hp,hk⟩ := Nat.find_spec ex
  exact ⟨a,ha,hp,fun b hb hb' => by have := Nat.find_min' ex ⟨b,hb,hb',rfl⟩; omega⟩

theorem Least.dvd (L : Least B i a) (hb : b ∈ B) : a i ∣ b i := by
  apply Int.dvd_of_emod_eq_zero
  by_contra h
  have e : (b-(b i / a i) • a) i = b i % a i := by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm,Int.emod_def]
  have p := (Int.emod_nonneg (b i) L.pos.ne').lt_of_ne (Ne.symm h)
  have h' := L.small _ (sub_mem hb (AddSubgroup.zsmul_mem _ L.mem (b i / a i))) (by rwa [e])
  rw [e] at h'
  exact (Int.emod_lt_of_pos _ L.pos).not_ge h'

theorem Least.all (L : Least B i a) (H : Balanced B D) (hb : b ∈ B) (j) : a i ∣ b j := by
  have hd : a i ∣ D := by
    simpa only [Pi.smul_apply,smul_eq_mul,mul_one] using L.dvd (H.multiple (fun _ => 1))
  obtain ⟨k,hk⟩ := hd
  have pk : 0 < k := pos_of_mul_pos_right (hk ▸ H.pos) L.pos.le
  obtain ⟨z,hz⟩ := L.dvd hb
  have h := H.zero (AddSubgroup.zsmul_mem _ hb k) (i := i)
    (by rw [Pi.smul_apply,smul_eq_mul,hz,← mul_assoc,mul_comm k,← hk]; exact dvd_mul_right ..) j
  rw [Pi.smul_apply,smul_eq_mul,hk,mul_comm (a i)] at h
  exact (mul_dvd_mul_iff_left pk.ne').mp h

theorem Least.step (L : Least B i a) (H : Balanced B D) (K : Least B j b) :
    a i = b j :=
  le_antisymm (Int.le_of_dvd K.pos (L.all H K.mem _)) (Int.le_of_dvd L.pos (K.all H L.mem _))

structure Scale (B : AddSubgroup Coeff) (D g : ℤ) : Prop extends Balanced B D where
  hp : 0 < g
  lt : g < D
  dvd : ∀ a ∈ B, ∀ i, g ∣ a i
  gen : ∀ i, ∃ a ∈ B, a i = g

theorem Balanced.scale (H : Balanced B D) (hn : ∃ a ∈ B, ∃ i, ¬D ∣ a i) :
    ∃ g, Scale B D g := by
  obtain ⟨a,ha,i,hi⟩ := hn
  obtain ⟨b,hb⟩ := H.least i
  have h : b i < D := by
    have d : b i ∣ D := by
      simpa only [Pi.smul_apply,smul_eq_mul,mul_one] using hb.dvd (H.multiple (fun _ => 1))
    exact (Int.le_of_dvd H.pos d).lt_of_ne (fun e => hi (e ▸ hb.dvd ha))
  refine ⟨_,H,hb.pos,h,fun _ hc => hb.all H hc,fun j => ?_⟩
  obtain ⟨d,hd⟩ := H.least j
  exact ⟨_,hd.mem,hd.step H hb⟩

variable {g : ℤ} (S : Scale B D g)
namespace Scale
include S

theorem gap (ha : a ∈ B) (i) (hi : 0 < a i) : g ≤ a i :=
  Int.le_of_dvd hi (S.dvd _ ha _)

theorem opposite (ha : a ∈ B) (hi : a i = D-g) (hj : a j = g) (hb : b ∈ B) :
    D ∣ b i+b j := by
  obtain ⟨z,hz⟩ := S.dvd _ hb j
  have h := S.zero (sub_mem hb (AddSubgroup.zsmul_mem _ ha z)) (i := j)
    (by rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hj,mul_comm,hz,sub_self]; exact dvd_zero _) i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hi,mul_sub,sub_sub_eq_add_sub,
    mul_comm z g,← hz] at h
  exact (dvd_sub_left (dvd_mul_left D z)).mp h

end Scale

end UniformCount.Columns.Tetra
