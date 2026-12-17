module

public import OddCubes.HoleWeights
public import OddCubes.WeightLifts
public import OddCubes.Cyclic

/-! # The finite profile at one marking -/

@[expose] public section
namespace OddCubes.Counts
open Finset

variable {M g n x L : ℕ} [NeZero M] [NeZero g]
  {A Z D : Finset ℕ} {E : Finset (ZMod M)} {κ η : ℝ}

theorem sum_count (B : Finset ℕ) : ∑ i : ZMod g, count B i = #B := by
  simp only [count, row, ← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem sum_base (he : M < 3 * #E) : (g : ℝ) / 3 ≤ ∑ i : ZMod g, base E i := by
  simp only [base, ← sum_div, ← mul_sum, ← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ _ => mem_univ _)]
  rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos M))]
  have hc : (M : ℝ) ≤ 3 * (#E : ℝ) := by exact_mod_cast he.le
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg g)]

omit [NeZero g] in
theorem split_count (hz : Z ⊆ D) (i : ZMod g) : count D i = count (D \ Z) i + count Z i := by
  have hs : row (D \ Z) i = row D i \ row Z i := by ext; simp; tauto
  unfold count
  rw [hs,← Nat.cast_add, card_sdiff_add_card_eq_card (show row Z i ⊆ row D i from filter_subset_filter _ hz)]

variable (s : Stage n x A κ η E)
include s

omit [NeZero M] [NeZero g] in
theorem Stage.del_nonneg (D : Finset ℕ) (i : ZMod g) : 0 ≤ C n x D i := by
  have : (x : ℝ) < n := Nat.cast_lt.mpr s.lt
  unfold C count
  positivity

omit [NeZero M] in
theorem Stage.del_sum (hd : (#D : ℝ) ≤ κ * n) :
    ∑ i : ZMod g, C n x D i ≤ 2 * κ * g := by
  have hm : (x : ℝ) < n := Nat.cast_lt.mpr s.lt
  have hh : 2 * (x : ℝ) ≤ n := by exact_mod_cast s.half
  simp only [C,← sum_div,← mul_sum,sum_count]
  rw [div_le_iff₀ (sub_pos.mpr hm)]
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg g),
    mul_le_mul_of_nonneg_left hh (mul_nonneg s.pos.le (Nat.cast_nonneg g))]

theorem Stage.mean (hd : (#D : ℝ) ≤ κ * n) (ha : (2/3 + 100 * κ) * n ≤ #A) :
    (1/3 + 4*κ) * g < ∑ i : ZMod g, linkProfile (H n x A κ (base E)) (C n x D) κ i := by
  have hm : (x : ℝ) < n := Nat.cast_lt.mpr s.lt
  have hh : 2 * (x : ℝ) ≤ n := by exact_mod_cast s.half
  have hhole : ∑ i : ZMod g, count (holes n A) i ≤ (1 / 3 - 100 * κ) * n := by
    rw [sum_count]
    have hs : A ⊆ Ioo 0 n := fun v hv => mem_Ioo.mpr ⟨(s.sym _ hv).1,(s.sym _ hv).2.1⟩
    have h : #(holes n A) + #A ≤ n := by
      rw [holes, card_sdiff_add_card_eq_card hs,Nat.card_Ioo]
      omega
    have h' : (#(holes n A) : ℝ) + #A ≤ n := by exact_mod_cast h
    linarith
  have h := (profile_weight_sums (Nat.cast_nonneg x) hh hm
    (mul_nonneg (by norm_num) s.pos.le) s.pos.le hhole (sum_base s.dense)
    (C := count D) (by rwa [sum_count])).1
  have hh' : ∑ i : ZMod g, H n x A κ (base E) i ≤ (1/3 - 99*κ) * g := by
    simp only [H,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    linarith only [h]
  refine lt_of_lt_of_le ?_ (linkProfile_sum hh' (s.del_sum hd))
  exact mul_lt_mul_of_pos_right (by linarith [s.pos]) (Nat.cast_pos.mpr (NeZero.pos g))

theorem Stage.overlap (hb : Budget g M n x A η κ) (hg : g ∣ M) (hx : g ∣ x)
    (hz : Z ⊆ link (n-x) A) (i : ZMod g) :
    (1 - 2 * H n x A κ (base E) i - C n x (link (n-x) A \ Z) i) *
      (((n-x)/g : ℕ) : ℝ) ≤ count Z i := by
  have hm : (x : ℝ) < n := Nat.cast_lt.mpr s.lt
  have h := s.pairs hb (Nat.gcd_eq_right hg) (base E)
    (fun r => by rw [ZMod.cast_id]) le_rfl i
  rw [(ZMod.natCast_eq_zero_iff x g).mpr hx,add_zero,C,split_count hz,mul_add,add_div] at h
  have he : ((g : ℝ) * (((n-x)/g : ℕ) : ℝ)) = (n : ℝ)-x := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_sub (hg.trans s.dvd) hx),Nat.cast_sub s.lt.le]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos g) : (0 : ℝ) < g)
  rw [mul_left_comm,he,← le_div_iff₀ (sub_pos.mpr hm)]
  unfold C
  linarith only [h]


omit [NeZero g] in
/-- At an absent lift, every link point is a deletion. -/
theorem Stage.missing {k y t : ℕ} [NeZero k]
    (hb : Budget k M n x A η κ) (hg : Nat.gcd M k = g)
    (a : ZMod k → ℝ) (ha : ∀ r, a r = base E (r.cast : ZMod g))
    (hy : y ≤ x) (ht : t ∣ k) (r : ZMod k)
    (hr : (r.cast : ZMod t) ∉ Z.image (Nat.cast : ℕ → ZMod t)) :
    1 ≤ H n x A κ a r + H n x A κ a (r+(y : ZMod k)) +
      C n x (link (n-y) A \ Z) r := by
  have h : row (link (n-y) A \ Z) r = row (link (n-y) A) r := by
    ext v
    simp only [mem_row,mem_sdiff]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    intro hv
    exact hr (mem_image.mpr ⟨v,hv,by rw [← h.2,ZMod.cast_natCast ht]⟩)
  rw [C,count,h]
  exact s.pairs hb hg a ha hy r

theorem Stage.profile (hgm : g ∣ M) (hgx : g ∣ x)
    (hb : Budget g M n x A η κ)
    (href : ∀ q : ℕ, κ * q ≤ 1 → q ∣ (n-x)/g →
      Nat.gcd n (g*q) = g ∧ Nat.gcd M (g*q) = g ∧ Budget (g*q) M n x A η κ)
    (hz : Z ⊆ link (n-x) A) (hs : Symmetric (n-x) Z) (ht : testedPairs (n-x) g Z = ∅) :
    Profile (Z.image (Nat.cast : ℕ → ZMod g))
      (linkProfile (H n x A κ (base E)) (C n x (link (n-x) A \ Z)) κ) := by
  have hgn := hgm.trans s.dvd
  have hgm' := Nat.dvd_sub hgn hgx
  refine cyclic_profile (Nat.sub_pos_of_lt s.lt) hgm' hs ht
    (s.nonneg hb (Nat.gcd_eq_right hgm) _ (fun r => by rw [ZMod.cast_id]))
    (s.del_nonneg _) s.pos ?_ ?_ (s.overlap hb hgm hgx hz) ?_
  · intro i
    rw [H,H,count,count,row_neg (holes_symm s.sym) hgn,base_neg hgm s.neg]
  · have hd : Symmetric (n-x) (link (n-x) A \ Z) := by
      intro v hv
      obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
      obtain ⟨hp,hl,hr⟩ := link_symmetric _ _ v hv
      refine ⟨hp,hl,mem_sdiff.mpr ⟨hr,fun h => hn ?_⟩⟩
      simpa [Nat.sub_sub_self hl.le] using (hs _ h).2.2
    intro i
    rw [C,C,count,count,row_neg hd hgm']
  · intro q _ hq hqd
    obtain ⟨hn,hm,hb'⟩ := href q hq hqd
    refine current_lifts hgn hn s.pos (s.nonneg hb' hm _ (fun _ => rfl))
      (s.del_nonneg _) ?_
    intro r hr
    have hx : (n : ZMod (g*q)) = x := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact (Nat.modEq_iff_dvd' s.lt.le).mpr (Nat.mul_dvd_of_dvd_div hgm' hqd) |>.symm
    rw [hx]
    exact s.missing hb' hm _ (fun _ => rfl) le_rfl (dvd_refl _) r
      (by simpa only [ZMod.cast_id] using hr)

theorem Stage.earlier {d y : ℕ} [NeZero d] (hgm : g ∣ M) (hdm : d ∣ M)
    (hdy : d ∣ y) (hy : y ≤ x) (hu : IsUnit (y : ZMod g))
    (hb : Budget (g*d) M n x A η κ)
    (hs : 2 * #(Z.image (Nat.cast : ℕ → ZMod d)) ≤ d)
    (hd : (#(link (n-y) A \ Z) : ℝ) ≤ κ * n) (D : Finset ℕ) :
    (y : ZMod g) ∈ shifts (linkProfile (H n x A κ (base E)) (C n x D) κ) (4 * κ) := by
  have hgd := ((ZMod.isUnit_iff_coprime _ _).mp hu).symm.of_dvd_right hdy
  have hdiv := hgd.mul_dvd_of_dvd_of_dvd hgm hdm
  have h := Nat.gcd_eq_right hdiv
  exact earlier_lifts hgd hdy hu hs
    (s.nonneg hb h _ (fun r => by rw [ZMod.cast_id])) (s.del_nonneg _)
    (s.missing hb h _ (fun r => by rw [ZMod.cast_id]) hy (dvd_mul_left ..))
    (s.del_sum hd) (linkProfile_le (s.del_nonneg D) s.pos.le)

end OddCubes.Counts
