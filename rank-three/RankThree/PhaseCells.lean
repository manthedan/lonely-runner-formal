module

public import RankThree.PhaseCompare
public import RankThree.Smooth
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Pigeonhole

/-! Simultaneous approximation. The cells depend only on the difference
count. Two frequencies agreeing to a fixed mesh on cell representatives
give a positive bounded multiplier with small residues on every translate. -/

public section
namespace RankThree
variable {G ι : Type} [AddCommGroup G] {e C : ℕ} [NeZero e]

private def mesh {R : ℕ} (hR : 1 ≤ R) (x : ZMod e) : Fin R :=
  ⟨R*x.val/e, (Nat.div_lt_iff_lt_mul (NeZero.pos e)).mpr
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hR)⟩

private theorem mesh_close {R : ℕ} (hR : 1 ≤ R) (x y : ZMod e)
    (h : mesh hR x = mesh hR y) :
    ∃ z : ℤ, (R : ℤ) * |z| ≤ (e : ℤ) ∧ (z : ZMod e) = x - y := by
  have he := NeZero.pos e
  have hx := Nat.lt_mul_div_succ (R*x.val) he
  have hy := Nat.lt_mul_div_succ (R*y.val) he
  have hxy : R*x.val/e = R*y.val/e := congrArg Fin.val h
  rw [hxy, Nat.mul_add, Nat.mul_one] at hx
  rw [Nat.mul_add, Nat.mul_one] at hy
  have hl := Nat.mul_div_le (R*y.val) e
  have hl' := Nat.mul_div_le (R*x.val) e
  rw [hxy] at hl'
  refine ⟨(x.val:ℤ)-y.val, ?_, by simp⟩
  rw [← abs_of_nonneg (by positivity : (0:ℤ) ≤ R), ← abs_mul, mul_sub,
    ← Int.natCast_mul, ← Int.natCast_mul, abs_le]
  omega

private theorem difference [Nonempty ι] {R : ℕ} (hR : 1 ≤ R)
    (f : ι → Fin C) (u : ι → G) (v : ι → ZMod e)
    (h : ∀ n : Fin (R^C+1), ∃ χ : G →+ ZMod e, ∀ i j, f i = f j →
      (R : ℤ)*|(n.val • v i + χ (u i) - (n.val • v j + χ (u j))).valMinAbs| ≤ (e : ℤ)) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ R^C ∧ ∃ χ : G →+ ZMod e, ∀ i,
      ∃ z : ℤ, (R : ℤ)*|z| ≤ 3*(e : ℤ) ∧ (z : ZMod e) = n • v i + χ (u i) := by
  classical
  choose χ hχ using h
  have ex (j : Fin C) : ∃ i : ι, (∃ k, f k = j) → f i = j := by
    by_cases hh : ∃ k, f k = j
    · exact ⟨_, fun _ => hh.choose_spec⟩
    exact ⟨Classical.arbitrary _, fun h => (hh h).elim⟩
  choose r hr using ex
  let g (n : Fin (R^C+1)) (i : ι) := n.val • v i + χ n (u i)
  let code (n : Fin (R^C+1)) (j : Fin C) := mesh hR (g n (r j))
  obtain ⟨n,m,hnm,hcode⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by simp)
  wlog hlt : m < n generalizing m n
  · exact this m n hnm.symm hcode.symm (lt_of_le_of_ne (le_of_not_gt hlt) hnm)
  have hmn : m.val < n.val := hlt
  refine ⟨n.val-m.val,by omega,by omega, χ n - χ m, ?_⟩
  intro i
  let j := r (f i)
  have hij : f i = f j := (hr _ ⟨i,rfl⟩).symm
  obtain ⟨z,hz,ez⟩ := mesh_close hR (g n j) (g m j) (congrFun hcode (f i))
  refine ⟨(g n i - g n j).valMinAbs + z - (g m i - g m j).valMinAbs, ?_, ?_⟩
  · have hx := hχ n i j hij
    have hy := hχ m i j hij
    unfold g
    rw [← abs_of_nonneg (by positivity : (0:ℤ) ≤ R), ← abs_mul, abs_le] at hx hy hz ⊢
    rw [mul_sub, mul_add]
    omega
  rw [Int.cast_sub, Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, ez, sub_nsmul _ hmn.le,
    AddMonoidHom.sub_apply]
  unfold g
  abel

/-- Bound for the multiplier from the finite partition and the phase mesh. -/
@[expose] def phaseBound (K : ℕ) : ℕ :=
  let L := 10^8*K^8
  let C := ((4*L+1)^2) ^ (2*L)^2
  8*L*100000^C

/-- At mesh resolution `R`, the smoothing parameter is `1000 * R * K^8`. -/
@[expose] def finePhaseBound (K R : ℕ) : ℕ :=
  let L := 1000*R*K^8
  let C := ((4*L+1)^2) ^ (2*L)^2
  8*L*R^C

/-- The threshold D works for all ambient groups and moduli. -/
theorem phase_cells_at (K R : ℕ) (hK : 1 ≤ K) (hR : 1 ≤ R) :
    ∃ D : ℕ, D = finePhaseBound K R ∧ 1 ≤ D ∧
    ∀ {G ι : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty ι]
      {e : ℕ} [NeZero e], (∀ x : G, e • x = 0) →
    ∀ (S : Finset G), Fintype.card G ≤ K*S.card →
    ∀ (B : G → ZMod e) (u : ι → G) (v : ι → ZMod e),
    (∀ i j, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a-b+u i=c-d+u j → ∃ z : ℤ, (D:ℤ)*|z| ≤ e ∧
        (z : ZMod e) = (B a - B b + v i) - (B c - B d + v j)) →
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ D ∧ ∃ χ : G →+ ZMod e, ∀ i,
      ∃ z : ℤ, (R : ℤ)*|z| ≤ 3*(e : ℤ) ∧ (z : ZMod e) = n • v i + χ (u i) := by
  let L := 1000*R*K^8
  have hl : 1 ≤ L := by unfold L; exact Nat.mul_pos (Nat.mul_pos (by decide) hR) (Nat.pow_pos hK)
  let C := ((4*L+1)^2) ^ (2*L)^2
  let D := 8*L*R^C
  have hd : R^C ≤ D := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨D,rfl,(Nat.pow_pos hR).trans_le hd, ?_⟩
  intro G ι _ _ _ _ e _ hexp S hs B u v h
  obtain ⟨f,hf⟩ := smooth_partition_explicit L hl S
  have aux (n : Fin (R^C+1)) : ∃ χ : G →+ ZMod e, ∀ i j, f (u i) = f (u j) →
      (R : ℤ)*|(n.val • v i + χ (u i) - (n.val • v j + χ (u j))).valMinAbs| ≤ (e : ℤ) := by
    have hh (i j : ι) (a) (ha : a ∈ S) (b) (hb : b ∈ S) (c) (hc : c ∈ S)
        (d) (hd : d ∈ S) (hij : a-b+u i=c-d+u j) :
        ∃ z : ℤ, 8*L*|z| ≤ (e : ℤ) ∧ (z : ZMod e) =
          (n.val • B a - n.val • B b + n.val • v i) -
          (n.val • B c - n.val • B d + n.val • v j) := by
      obtain ⟨z,hz,ez⟩ := h i j a ha b hb c hc d hd hij
      refine ⟨n.val*z, ?_, ?_⟩
      · rw [abs_mul, Nat.abs_cast, ← mul_assoc]
        apply le_trans _ hz
        unfold D
        push_cast
        gcongr
        exact_mod_cast (show n.val ≤ R^C by omega)
      rw [Int.cast_mul, Int.cast_natCast, ez, ← nsmul_eq_mul, smul_sub, smul_add, smul_add,
        smul_sub, smul_sub]
    obtain ⟨χ,hχ⟩ := phase_compare_at hexp S K L R hK hR le_rfl hs
      (fun a => n.val • B a) u (fun i => n.val • v i) hh
    exact ⟨χ, fun i j h => hχ i j (hf _ _ h)⟩
  obtain ⟨n,hn,hn',hχ⟩ := difference hR (fun i => f (u i)) u v aux
  exact ⟨n,hn,hn'.trans hd,hχ⟩

/-- The threshold D works for all ambient groups and moduli. -/
theorem phase_cells (K : ℕ) (hK : 1 ≤ K) : ∃ D : ℕ, D = phaseBound K ∧ 1 ≤ D ∧
    ∀ {G ι : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty ι]
      {e : ℕ} [NeZero e], (∀ x : G, e • x = 0) →
    ∀ (S : Finset G), Fintype.card G ≤ K*S.card →
    ∀ (B : G → ZMod e) (u : ι → G) (v : ι → ZMod e),
    (∀ i j, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a-b+u i=c-d+u j → ∃ z : ℤ, (D:ℤ)*|z| ≤ e ∧
        (z : ZMod e) = (B a - B b + v i) - (B c - B d + v j)) →
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ D ∧ ∃ χ : G →+ ZMod e, ∀ i,
      ∃ z : ℤ, 100000*|z| ≤ 3*(e : ℤ) ∧ (z : ZMod e) = n • v i + χ (u i) :=
  phase_cells_at K 100000 hK (by decide)

end RankThree
