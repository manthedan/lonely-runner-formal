module

public import UniformCount.Switching

/-! Maximal disjoint configurations (Projection §3). Charge all endpoints
in one pool to its label, and use a fresh label for each outside position. -/

@[expose] public section
namespace UniformCount.Switch
open Finset
variable {I J G V : Type} [DecidableEq I] [DecidableEq J]
  [AddCommGroup G] [AddCommGroup V] {m q R : ℕ}

/-- Greedy deletion, with the cost charged to distinct labels. -/
theorem hit_or_pack (tag : I → J) (P : Switch I → Prop)
    (hc : ∀ e, P e → (e.used.image tag).card ≤ R) (m : ℕ) :
    (∃ D : Finset I, (D.image tag).card ≤ m*R ∧
      ∀ e, P e → Disjoint D e.used → False) ∨
    ∃ E : Fin m → Switch I, Pairwise (fun i j => Disjoint (E i).used (E j).used) ∧
      ∀ i, P (E i) := by
  induction m generalizing P with
  | zero =>
    exact Or.inr ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    by_cases hex : ∃ e, P e
    · obtain ⟨e, he⟩ := hex
      rcases ih (fun f => P f ∧ Disjoint e.used f.used) (fun f hf => hc f hf.1) with
        ⟨D, hD, hit⟩ | ⟨E, hd, hp⟩
      · refine Or.inl ⟨D ∪ e.used, ?_, ?_⟩
        · rw [image_union, Nat.succ_mul]
          exact (card_union_le _ _).trans (Nat.add_le_add hD (hc _ he))
        · intro f hf hdis
          obtain ⟨h₁,h₂⟩ := disjoint_union_left.mp hdis
          exact hit f ⟨hf, h₂⟩ h₁
      · refine Or.inr ⟨Fin.cons e E, ?_, ?_⟩
        · intro i j hij
          cases i using Fin.cases <;> cases j using Fin.cases <;>
            simp only [Fin.cons_zero, Fin.cons_succ]
          · exact (hij rfl).elim
          · exact (hp _).2
          · exact (hp _).2.symm
          · exact hd (fun h => hij (congrArg Fin.succ h))
        · intro i
          cases i using Fin.cases with
          | zero => exact he
          | succ i => exact (hp i).1
    · exact Or.inl ⟨∅, by simp, fun e he _ => hex ⟨e, he⟩⟩

/-- Only pairs and triples are needed for the lift comparison. -/
inductive Config (P : Switch I → Prop) : Switch I → Prop
  | pair {e f} : P e → P f → Disjoint e.used f.used → Config P (e.join f)
  | triple {e f g} : P e → P f → P g → Disjoint e.used f.used →
      Disjoint e.used g.used → Disjoint f.used g.used → Config P ((e.join f).join g)

theorem config_cost (tag : I → J) (P : Switch I → Prop)
    (hc : ∀ e, P e → (e.used.image tag).card ≤ R)
    (e : Switch I) (he : Config P e) : (e.used.image tag).card ≤ 3*R := by
  have h (e f : Switch I) : ((e.join f).used.image tag).card ≤
      (e.used.image tag).card + (f.used.image tag).card := by
    rw [used_join, image_union]
    exact card_union_le _ _
  cases he with
  | @pair e f he hf _ => exact (h e f).trans (by have := hc _ he; have := hc _ hf; omega)
  | @triple e f g he hf hg _ _ _ =>
    exact (h _ g).trans ((Nat.add_le_add (h e f) (hc _ hg)).trans
      (by have := hc _ he; have := hc _ hf; omega))

/-- The filler supplies one base vector zero for any disjoint family.
After removing a bounded set of labels, every kernel comparison is torsion. -/
theorem remove_configs (hm : 1 ≤ m) (a : I → G) {ι : ZMod q →+ G} (π : G →+ V)
    (he : π.ker = ι.range) (A : Finset (ZMod q)) (hA : A.card < m)
    (ha : ∀ t : Finset I, t.Nonempty → ∀ c, ∑ i ∈ t, a i = ι c → c ∈ A)
    (tag : I → J) (P : Switch I → Prop)
    (hc : ∀ e, P e → (e.used.image tag).card ≤ R)
    (fill : ∀ E : Fin m → Switch I, Pairwise (fun i j => Disjoint (E i).used (E j).used) →
      (∀ i, Config P (E i) ∧ π (delta a (E i)) = 0) →
      ∃ F : Finset I, F.Nonempty ∧ (∀ i, Disjoint F (E i).used) ∧
        π ((∑ i ∈ F, a i) + ∑ j, ∑ i ∈ (E j).left, a i) = 0) :
    ∃ D : Finset I, (D.image tag).card ≤ m*(3*R) ∧
      ∀ e, Config P e → Disjoint D e.used → π (delta a e) = 0 →
        (m-1).factorial • delta a e = 0 := by
  let Bad (e : Switch I) := Config P e ∧ π (delta a e) = 0 ∧ (m-1).factorial • delta a e ≠ 0
  rcases hit_or_pack tag Bad (fun e h => config_cost tag P hc e h.1) m with
    ⟨D,hD,hit⟩ | ⟨E,hd,h⟩
  · exact ⟨D,hD,fun e he hd hz => by_contra fun hn => hit e ⟨he,hz,hn⟩ hd⟩
  obtain ⟨F, hn, hf, h0⟩ := fill E hd (fun i => ⟨(h i).1, (h i).2.1⟩)
  exact (hA.not_ge (many_marks hm a he A ha E hd
    (fun i => (h i).2.1) (fun i => (h i).2.2) F hn hf h0)).elim

end UniformCount.Switch
