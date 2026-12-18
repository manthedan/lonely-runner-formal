module

public import UniformCount.PlanarShort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A long boundary ray forces a long opposite ray. Even if negative
columns occur, a reach of at most one allows no negative terminal index. -/

public section
namespace UniformCount.Planar
open Finset Width Levels

variable {I G : Type} [Fintype I] [AddCommGroup G]
  {m h : ℕ} {δ : ℝ} {w : I → ℝ} {x y : I → ℤ} {χ : Point →+ G} {C : Finset G}

theorem coordinates (χ : Point →+ G) (i j : ℤ) :
    χ (i,j) = i • χ (1,0) + j • χ (0,1) := by
  rw [← map_zsmul,← map_zsmul,← map_add]
  simp

theorem fill (hw : ∀ i, 0 < w i) (hu : 0 < U w x y) (hv : 0 ≤ V w x y)
    (t : I → ℝ) (ht : Fits w t) {z : ℝ} (hl : dot t x - V w x y < z)
    (hr : z < dot t x + U w x y) (hz : ∀ i, y i = 0 → t i = 0) :
    ∃ b, Fits w b ∧ (∀ i, y i = 0 → 0 < b i) ∧
      (∀ i, y i ≠ 0 → b i = t i) ∧ dot b x = z ∧ dot b y = dot t y := by
  classical
  let r := (z-dot t x+V w x y)/(U w x y+V w x y)
  have hp := add_pos_of_pos_of_nonneg hu hv
  have h1 : 0 < r := div_pos (by linarith) hp
  have h2 : r < 1 := (div_lt_one hp).mpr (by linarith)
  let b i := if y i = 0 then (if 0 < x i then r else 1-r)*w i else t i
  have h (i) (hi : y i = 0) : 0 < b i ∧ b i < w i := by
    unfold b; rw [ite_eq_left hi]; split <;> constructor <;> nlinarith [hw i]
  refine ⟨b,fun i => ?_,fun i hi => (h i hi).1,fun i hi => ite_eq_right hi,?_,?_⟩
  · by_cases hi : y i = 0
    · exact ⟨(h i hi).1.le,(h i hi).2⟩
    simpa [b,hi] using ht i
  · have eq : dot b x = dot t x+r*U w x y-(1-r)*V w x y := by
      simp only [dot,U,V,pos,neg,sum_filter,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : y i = 0
      · rcases lt_trichotomy (x i) 0 with hh|hh|hh <;>
          simp [b,hi,hz _ hi,hh,not_lt.mpr (le_of_lt (by first | exact hh | omega))] <;> ring
      simp [b,hi]
    rw [eq]; linarith [show r * (U w x y+V w x y) = z-dot t x+V w x y from
      div_mul_cancel₀ _ hp.ne']
  exact sum_congr rfl fun i _ => by by_cases hi : y i = 0 <;> simp [b,hi]

theorem level (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 ≤ y i)
    {j : ℤ} (hj : 0 < j) (h : (j:ℝ) < ∑ i ∈ above y, w i) :
    ∃ t, Fits w t ∧ (∀ i, y i = 0 → t i = 0) ∧
      (∀ i, y i ≠ 0 → 0 < t i) ∧ dot t y = j := by
  have hle : (∑ i ∈ above y, w i) ≤ dot w y := by
    rw [above,sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    next hi =>
      exact le_mul_of_one_le_right (hw _).le (by exact_mod_cast
        (show 1 ≤ y i by have := hy i; omega))
    exact mul_nonneg (hw _).le (by exact_mod_cast hy i)
  let r := (j:ℝ)/dot w y
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hp := hj'.trans (h.trans_le hle)
  have hr : 0 < r := div_pos hj' hp
  have hr' : r < 1 := (div_lt_one hp).mpr (h.trans_le hle)
  let t i := if y i = 0 then 0 else r*w i
  refine ⟨t,fun i => ?_,fun i hi => ite_eq_left hi,fun i hi => by simp [t,hi,mul_pos hr (hw i)],?_⟩
  · unfold t; split
    · exact ⟨le_rfl,hw _⟩
    exact ⟨(mul_pos hr (hw _)).le,mul_lt_of_lt_one_left (hw _) hr'⟩
  calc
    _ = r*dot w y := by
      unfold dot; rw [mul_sum]
      exact sum_congr rfl fun i _ => by by_cases hi : y i = 0 <;> simp [t,hi,mul_assoc]
    _ = _ := div_mul_cancel₀ _ hp.ne'

theorem Board.stop (H : Board m h δ w x y χ C) (hy : ∀ i, 0 ≤ y i)
    (hu : 1 < U w x y) (a : G) (ha : a ∈ C) (hs : a+χ (1,0) ∉ C) :
    ∃ l : ℤ, (l:ℝ)+1 < U w x y ∧ (l < 0 → 1 < V w x y) ∧ a = l • χ (1,0) := by
  obtain ⟨t,ht⟩ := unit_step H.hw hu
  obtain ⟨b,p,hb,hp,rfl⟩ := H.terminal t ht a ha hs
  have hz : p.2 = 0 := by
    by_contra h
    have hpos := lt_of_le_of_ne (height_nonneg (fun i => (hb i).1) hy hp) (Ne.symm h)
    exact hs (by rw [← map_add]; exact H.colors _ (transverse_open ht.1 hb ht.2.2 hp hpos))
  refine ⟨p.1,?_,?_,by rw [← map_zsmul]; simp; exact congrArg χ (Prod.ext rfl hz)⟩
  · have hf : Fits w (b+t) := fun i => ⟨add_nonneg (hb i).1 (ht.1 i).1,lt_sub_iff_add_lt.mp (hb i).2⟩
    have he (v) : dot (b+t) v = dot b v + dot t v := by simp [dot,add_mul,sum_add_distrib]
    have hi := ray_limit hf hy (by rw [he,hp.2,ht.2.2.2,hz]; simp) (one_pos.trans hu)
    simpa [he,hp.1,ht.2.2.1] using hi
  intro hl
  have hf : Fits w b := fun i => ⟨(hb i).1,(hb i).2.trans_le (sub_le_self _ (ht.1 i).1)⟩
  have hi := neg_ray hf hy (by rw [hp.2,hz,Int.cast_zero])
    (by rw [hp.1]; exact_mod_cast hl)
  rw [hp.1] at hi
  exact lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ -p.1 by omega)) hi

theorem Board.opposite [Finite G] (H : Board m h δ w x y χ C) (hy : ∀ i, 0 ≤ y i)
    (hu : 1 < U w x y) : 1 < V w x y := by
  by_contra! hv
  obtain ⟨t,hcard,ht⟩ := H.off
  let n := ⌈U w x y⌉₊ - 1
  have hceil := Nat.le_ceil (U w x y)
  have hn : 0 < n := by
    have : 1 < ⌈U w x y⌉₊ := by exact_mod_cast hu.trans_le hceil
    unfold n; omega
  have hn' : (n:ℝ) < U w x y :=
    lt_of_not_ge fun h => by have := Nat.ceil_le.mpr h; unfold n at *; omega
  have hr : U w x y ≤ (n:ℝ)+1 := hceil.trans (by exact_mod_cast
    (show ⌈U w x y⌉₊ ≤ n+1 by unfold n; omega))
  have stop (a) (ha : a ∈ C) (hs : a+χ (1,0) ∉ C) :
      ∃ l : ℕ, l < n ∧ a = l • χ (1,0) := by
    obtain ⟨l,hl,hl',he⟩ := H.stop hy hu a ha hs
    have hp := le_of_not_gt fun h => hv.not_gt (hl' h)
    have hlt : l < (n:ℤ) := by exact_mod_cast (show (l:ℝ) < n by linarith)
    exact ⟨l.toNat,by omega,by rw [← natCast_zsmul,Int.toNat_of_nonneg hp,he]⟩
  suffices ∃ z ∈ AddSubgroup.zmultiples (χ (1,0)), ∀ i : ℕ, i < n → z+i • χ (1,0) ∈ C by
    obtain ⟨z,hz,hs⟩ := this
    exact pointed hn H.miss hz hs stop
  apply boundary_run (d := χ (0,1)) hn hcard H.miss
  · intro a ha hs
    obtain ⟨l,_,he⟩ := stop a ha hs
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨l,by rw [natCast_zsmul,he]⟩
  intro j hj hj'
  obtain ⟨s,hf,hz,hp,hs⟩ := level H.hw hy hj ((show (j:ℝ) ≤ t by exact_mod_cast hj').trans_lt ht)
  have hv' := (sum_nonneg fun i _ => (H.hw i).le).trans (neg_mass H.hw x y)
  refine ⟨dot s x,dot s x+U w x y,by linarith,fun i hi hi' => ?_⟩
  obtain ⟨b,hb,hp',he,hx,hy'⟩ := fill H.hw (one_pos.trans hu) hv' s hf (by linarith : dot s x - V w x y < i) hi' hz
  rw [← coordinates]
  apply H.colors
  refine ⟨b,fun k => ⟨?_,(hb k).2⟩,hx,hy'.trans hs⟩
  by_cases hk : y k = 0
  · exact hp' _ hk
  rw [he k hk]; exact hp _ hk

end UniformCount.Planar
