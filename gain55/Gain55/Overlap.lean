module

public import Gain55.Projection

@[expose] public section

/-!
A pointwise proof of the two alternatives in (13). Here the score on
the complement of the invariant set takes values -3, 1, 3 depending on
whether there are zero, one, or at least two hits.
-/

open MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n : ℝ} {V : Finset ℕ} {Q : ℕ}

def overlap (n : ℝ) (V : Finset ℕ) (Q : ℕ) :=
  cov n (mult Q V) * cov n (exc Q V)

def score (n : ℝ) (V : Finset ℕ) (Q : ℕ) : SF :=
  (4:ℝ) • cov n V + (2:ℝ) • multi n V - (3:ℝ) • (1:SF) -
    X n (mult Q V) - X n (mult Q V) * multi n V

theorem overlap_range (n : ℝ) (V : Finset ℕ) (Q : ℕ) (t) :
    0 ≤ overlap n V Q t ∧ overlap n V Q t ≤ cov n (mult Q V) t ∧
    overlap n V Q t ≤ X n (exc Q V) t := by
  have ha := cov_int n (mult Q V) t
  have hw := cov_int n (exc Q V) t
  have hle := cov_le n (exc Q V) t
  rw [overlap,mul_apply]
  rcases ha with h|h <;> rcases hw with k|k <;> rw [h,k] <;> constructor <;>
    first | constructor <;> linarith | linarith

theorem overlap_charge (n : ℝ) (V : Finset ℕ) (Q : ℕ) :
    av (overlap n V Q) ≤ charge n V (mult Q V) := by
  apply av_mono
  intro t
  rw [overlap,mul_apply,mul_apply]
  have hn := mul_nonneg (X_nn n (mult Q V) t) (multi_nn n V t)
  have he := split_X n Q V t
  have ha := cov_le n (mult Q V) t
  have hw := cov_le n (exc Q V) t
  rcases cov_int n (mult Q V) t with h|h
  · rw [h,zero_mul]; exact hn
  rcases cov_int n (exc Q V) t with k|k
  · rw [k,mul_zero]; exact hn
  rw [h,k,one_mul]
  have hm : multi n V t = 1 := by
    rcases multi_cases n V t with ⟨he,_⟩|⟨he,_⟩|⟨_,he⟩ <;> linarith
  rw [hm,mul_one]
  linarith

theorem score_inside {t} (h : 1 ≤ X n (mult Q V) t) :
    score n V Q t ≤ overlap n V Q t := by
  have he := split_X n Q V t
  have hw := X_nn n (exc Q V) t
  have hf := (overlap_range n V Q t).1
  rw [score,sub_apply,sub_apply,sub_apply,
    add_apply,smul_apply,smul_apply,smul_apply,
    one_sf,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_apply]
  rw [cov_apply,min_eq_left (by linarith : 1 ≤ X n V t)]
  rcases multi_cases n V t with ⟨ht,_⟩|⟨ht,hm⟩|⟨ht,hm⟩
  · linarith
  · rw [hm,mul_zero]; linarith
  rw [hm,mul_one]
  rcases X_int n (exc Q V) t with hw0|hw1
  · linarith
  rw [overlap,mul_apply,cov_apply,cov_apply,min_eq_left h,min_eq_left hw1]
  linarith

theorem score_outside {t} (h : X n (mult Q V) t = 0) :
    overlap n V Q t = 0 ∧
    ((X n (exc Q V) t = 0 ∧ score n V Q t = -3) ∨
     (X n (exc Q V) t = 1 ∧ score n V Q t = 1) ∨
     (2 ≤ X n (exc Q V) t ∧ score n V Q t = 3)) := by
  have he := split_X n Q V t
  rw [h,zero_add] at he
  constructor
  · rw [overlap,mul_apply,cov_apply,h,min_eq_right zero_le_one,zero_mul]
  simp only [score,sub_apply,add_apply,mul_apply,
    smul_apply,smul_eq_mul,one_sf,h,he,cov_apply]
  rcases multi_cases n V t with ⟨ht,hm⟩|⟨ht,hm⟩|⟨ht,hm⟩
  · norm_num [ht,hm]
  · norm_num [ht,hm]
  · norm_num [hm,min_eq_left (by linarith : 1 ≤ X n V t)]
    exact ht

theorem score_pair {t s} (he : X n (mult Q V) s = X n (mult Q V) t) :
    score n V Q t + score n V Q s - overlap n V Q t - overlap n V Q s
    + 2 * (overlap n V Q t * overlap n V Q s) ≤
      2 * (X n (exc Q V) t * X n (exc Q V) s) := by
  rcases X_int n (mult Q V) t with h|h
  · obtain ⟨hf,ht⟩ := score_outside h
    obtain ⟨hg,hs⟩ := score_outside (he.trans h)
    rw [hf,hg]
    rcases ht with ⟨ht,h1⟩|⟨ht,h1⟩|⟨ht,h1⟩ <;>
      rcases hs with ⟨hs,h2⟩|⟨hs,h2⟩|⟨hs,h2⟩ <;> nlinarith
  have h1 := overlap_range n V Q t
  have h2 := overlap_range n V Q s
  have h3 := mul_le_mul h1.2.2 h2.2.2 h2.1 (X_nn n (exc Q V) t)
  linarith [score_inside h, score_inside (h.trans_eq he.symm)]

theorem Almost.score_bound (H : Almost n V) (Q : ℕ) :
    fracN n (exc Q V) + 0.055 - charge n V (mult Q V) - 2 * J n V - 4 * holes n V ≤
      av (score n V Q) := by
  have hX : posSpeeds (mult Q V) := fun v h => H.pos v (Finset.mem_filter.mp h).1
  have hj := H.J_bounds.2.2.2
  rw [third,map_sub,H.sur] at hj
  simp only [score,map_sub,map_add,map_smul,smul_eq_mul,av_one,av_cov H.one H.pos,
    av_X H.one hX,charge]
  linarith [split_frac n Q V,H.mass]

theorem score_integral (n : ℝ) (V : Finset ℕ) (Q : ℕ) {z : UnitAddCircle}
    (hz : ∀ v : ℕ, Q ∣ v → v • z = 0) :
    av (score n V Q) - (av (overlap n V Q) - av (overlap n V Q * shift z (overlap n V Q))) ≤
      av (X n (exc Q V) * shift z (X n (exc Q V))) := by
  let F := overlap n V Q
  let W := X n (exc Q V)
  let T := score n V Q
  have h : av (T + shift z T - F - shift z F + (2:ℝ) • (F * shift z F)) ≤
      av ((2:ℝ) • (W * shift z W)) := by
    apply av_mono
    intro t
    simp only [T,F,W,add_apply,sub_apply,smul_apply,
      smul_eq_mul,mul_apply,shift_apply]
    exact score_pair (Q:=Q) (V:=V) (X_invariant n
      (fun v hv => hz v (Finset.mem_filter.mp hv).2 : ∀ v ∈ mult Q V, v • z = 0) t)
  simp only [map_add,map_sub,map_smul,smul_eq_mul,av_shift] at h
  unfold F W T at h
  linarith

end LonelyRunner.Gain55
