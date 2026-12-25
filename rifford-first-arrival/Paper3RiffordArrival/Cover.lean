module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certificates that trains do not cover given windows

A checker for the statement: no vector `x` of real numbers that satisfies given linear inequalities has
the property that finitely many trains cover finitely many windows, which are closed or half-open
intervals. The ends of the windows and the periods, offsets and radii of the trains are linear forms in `x`
with integer coefficients.

A certificate is a tree. At a node one point of a window is chosen. If it is covered, it lies in some
interval of some train, and this gives two more linear inequalities. For every train finitely many
intervals are followed further, and the others are excluded by a linear combination of the inequalities
found so far. At a leaf such a combination gives a contradiction. The checker verifies all combinations.
-/

@[expose] public section

namespace Paper3

namespace Cover

/-- A linear form, given by its coefficients. -/
abbrev Form := List ℤ

/-- The value of a form. -/
def Form.eval : Form → List ℝ → ℝ
  | a :: f, b :: x => a * b + Form.eval f x
  | _, _ => 0

/-- `f + c g`. -/
def Form.addMul : Form → ℤ → Form → Form
  | [], _, [] => []
  | [], c, b :: g => c * b :: Form.addMul [] c g
  | a :: f, _, [] => a :: f
  | a :: f, c, b :: g => (a + c * b) :: Form.addMul f c g

/-- A train: its intervals have center `offset + n * period` and radius `radius`. -/
structure Train where
  offset : Form
  period : Form
  radius : Form

/-- A window with the trains that may cover it: the closed interval from `left` to `right`, or the interval
without its right end if `halfOpen` is set. -/
structure Window where
  left : Form
  right : Form
  trains : List Train
  halfOpen : Bool := false

/-- The point `z` lies in the interval with index `n` of the train. -/
def Train.Mem (t : Train) (x : List ℝ) (n : ℤ) (z : ℝ) : Prop :=
  t.offset.eval x + n * t.period.eval x - t.radius.eval x < z ∧
    z < t.offset.eval x + n * t.period.eval x + t.radius.eval x

/-- The trains of the window cover it. -/
def Window.Covered (W : Window) (x : List ℝ) : Prop :=
  ∀ z, W.left.eval x ≤ z → z ≤ W.right.eval x → (W.halfOpen = true → z < W.right.eval x) →
    ∃ t ∈ W.trains, ∃ n : ℤ, t.Mem x n z

/-- A constraint: the form is positive if the first component is `true`, and nonnegative otherwise. -/
abbrev Constraint := Bool × Form

/-- The constraint holds at `x`. -/
def Constraint.Holds (c : Constraint) (x : List ℝ) : Prop :=
  0 ≤ c.2.eval x ∧ (c.1 = true → 0 < c.2.eval x)

/-- The sum of the constraints with the given multipliers, and whether a strict one is used. -/
def combine : List Constraint → List ℕ → Bool × Form
  | c :: C, m :: ms =>
    let r := combine C ms
    if m = 0 then r else (c.1 || r.1, Form.addMul r.2 m c.2)
  | _, _ => (false, [])

/-- The multipliers show that the constraints are contradictory. -/
def refutes (C : List Constraint) (ms : List ℕ) : Bool :=
  let r := combine C ms
  r.1 && r.2.all fun a => decide (a = 0)

/-- A certificate. -/
inductive Tree
  /-- The constraints are contradictory. For a train: no further interval contains the point. -/
  | leaf (ms : List ℕ)
  /-- Choose the point `P` of the window with index `w`. The multipliers show that it lies there. -/
  | point (w : ℕ) (P : Form) (mL mR : List ℕ) (T : Tree)
  /-- Distinguish the cases `f > 0` and `-f ≥ 0`. -/
  | cut (f : Form) (T T' : Tree)
  /-- The intervals of the next train from the index `lo` on, and the remaining trains. The multipliers
  exclude the indices below `lo`. -/
  | train (lo : ℤ) (ms : List ℕ) (T T' : Tree)
  /-- The interval with the current index, and the following ones. -/
  | next (T T' : Tree)
  /-- No train is left. -/
  | done

/-- What a certificate has to show. -/
inductive Goal
  /-- The constraints are contradictory. -/
  | absurd (C : List Constraint)
  /-- Under the constraints, no interval of the trains contains `P`. -/
  | trains (C : List Constraint) (P : Form) (ts : List Train)
  /-- Under the constraints, no interval of the train with index at least `n` contains `P`. -/
  | from (C : List Constraint) (P : Form) (t : Train) (n : ℤ)

/-- The form that is positive if `P` lies to the right of the left end of interval `n`. -/
def Train.leftForm (t : Train) (P : Form) (n : ℤ) : Form :=
  (((P.addMul (-1) t.offset).addMul (-n) t.period).addMul 1 t.radius)

/-- The form that is positive if `P` lies to the left of the right end of interval `n`. -/
def Train.rightForm (t : Train) (P : Form) (n : ℤ) : Form :=
  (((t.offset.addMul (-1) P).addMul n t.period).addMul 1 t.radius)

/-- The checker. -/
def check (Ws : List Window) : Tree → Goal → Bool
  | .leaf ms, .absurd C => refutes C ms
  | .leaf ms, .from C P t n => refutes ((true, t.leftForm P n) :: C) ms
  | .point w P mL mR T, .absurd C =>
    match Ws[w]? with
    | none => false
    | some W => refutes ((true, W.left.addMul (-1) P) :: C) mL &&
        refutes ((!W.halfOpen, P.addMul (-1) W.right) :: C) mR && check Ws T (.trains C P W.trains)
  | .cut f T T', .absurd C =>
    check Ws T (.absurd ((true, f) :: C)) && check Ws T' (.absurd ((false, Form.addMul [] (-1) f) :: C))
  | .train lo ms T T', .trains C P (t :: ts) =>
    refutes ((true, t.rightForm P (lo - 1)) :: C) ms && check Ws T (.from C P t lo) &&
      check Ws T' (.trains C P ts)
  | .next T T', .from C P t n =>
    check Ws T (.absurd ((true, t.leftForm P n) :: (true, t.rightForm P n) :: C)) &&
      check Ws T' (.from C P t (n + 1))
  | .done, .trains _ _ [] => true
  | _, _ => false

/-! ### Soundness -/

variable {x : List ℝ} {C : List Constraint} {P f g : Form} {t : Train} {Ws : List Window}

theorem eval_addMul (c : ℤ) : ∀ (f g : Form) (x : List ℝ),
    (f.addMul c g).eval x = f.eval x + c * g.eval x
  | [], [], x => by simp [Form.addMul, Form.eval]
  | [], b :: g, [] => by simp [Form.addMul, Form.eval]
  | [], b :: g, y :: x => by
    simp only [Form.addMul, Form.eval, eval_addMul c [] g x]
    push_cast; ring
  | a :: f, [], x => by cases x <;> simp [Form.addMul, Form.eval]
  | a :: f, b :: g, [] => by simp [Form.addMul, Form.eval]
  | a :: f, b :: g, y :: x => by
    simp only [Form.addMul, Form.eval, eval_addMul c f g x]
    push_cast; ring

theorem eval_eq_zero : ∀ (f : Form) (x : List ℝ), (f.all fun a => decide (a = 0)) = true →
    f.eval x = 0
  | [], x, _ => by simp [Form.eval]
  | a :: f, [], _ => by simp [Form.eval]
  | a :: f, y :: x, h => by
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Form.eval, h.1, eval_eq_zero f x h.2]
    simp

theorem combine_holds : ∀ (C : List Constraint) (ms : List ℕ), (∀ c ∈ C, c.Holds x) →
    Constraint.Holds (combine C ms) x
  | [], ms, _ => by simp [combine, Constraint.Holds, Form.eval]
  | c :: C, [], _ => by simp [combine, Constraint.Holds, Form.eval]
  | c :: C, m :: ms, h => by
    have ih := combine_holds C ms fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hc := h c List.mem_cons_self
    simp only [combine]
    split_ifs with hm
    · exact ih
    · have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have h1 := mul_nonneg hm'.le hc.1
      refine ⟨?_, fun hs => ?_⟩ <;> rw [eval_addMul, Int.cast_natCast]
      · linarith [ih.1]
      · rcases Bool.or_eq_true _ _ ▸ hs with hs | hs
        · linarith [ih.1, mul_pos hm' (hc.2 hs)]
        · linarith [ih.2 hs]

theorem not_of_refutes {ms : List ℕ} (h : refutes C ms = true) (hC : ∀ c ∈ C, c.Holds x) : False := by
  rw [refutes, Bool.and_eq_true] at h
  have h1 := (combine_holds C ms hC).2 h.1
  rw [eval_eq_zero _ x h.2] at h1
  exact lt_irrefl _ h1

theorem holds_cons {c : Constraint} (h : 0 < c.2.eval x) (hC : ∀ c ∈ C, c.Holds x) :
    ∀ d ∈ c :: C, d.Holds x := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact ⟨h.le, fun _ => h⟩
  · exact hC d hd

theorem eval_leftForm (n : ℤ) : (t.leftForm P n).eval x =
    P.eval x - (t.offset.eval x + n * t.period.eval x - t.radius.eval x) := by
  simp only [Train.leftForm, eval_addMul]; push_cast; ring

theorem eval_rightForm (n : ℤ) : (t.rightForm P n).eval x =
    t.offset.eval x + n * t.period.eval x + t.radius.eval x - P.eval x := by
  simp only [Train.rightForm, eval_addMul]; push_cast; ring

/-- The meaning of a goal at `x`. -/
def Goal.Holds (x : List ℝ) : Goal → Prop
  | .absurd C => ¬ ∀ c ∈ C, c.Holds x
  | .trains C P ts => (∀ c ∈ C, c.Holds x) → ∀ t ∈ ts, ∀ n : ℤ, ¬ t.Mem x n (P.eval x)
  | .from C P t m => (∀ c ∈ C, c.Holds x) → ∀ n : ℤ, m ≤ n → ¬ t.Mem x n (P.eval x)

/-- All trains that occur in a goal have nonnegative period. -/
def Goal.Periods (x : List ℝ) : Goal → Prop
  | .absurd _ => True
  | .trains _ _ ts => ∀ t ∈ ts, 0 ≤ t.period.eval x
  | .from _ _ t _ => 0 ≤ t.period.eval x

theorem holds_of_check (hW : ∀ W ∈ Ws, W.Covered x)
    (hp : ∀ W ∈ Ws, ∀ t ∈ W.trains, 0 ≤ t.period.eval x) :
    ∀ (T : Tree) (G : Goal), G.Periods x → check Ws T G = true → G.Holds x := by
  intro T
  induction T with
  | leaf ms =>
    rintro (C | ⟨C, P, ts⟩ | ⟨C, P, t, m⟩) hG h
    · exact fun hC => not_of_refutes h hC
    · simp [check] at h
    · intro hC n hn hmem
      refine not_of_refutes h (holds_cons ?_ hC)
      have h1 : (m : ℝ) ≤ n := by exact_mod_cast hn
      have h2 := mul_le_mul_of_nonneg_right h1 hG
      simp only [eval_leftForm]
      linarith [hmem.1]
  | point w P mL mR T ih =>
    rintro (C | ⟨C, P', ts⟩ | ⟨C, P', t, m⟩) hG h
    · intro hC
      simp only [check] at h
      split at h
      · simp at h
      · rename_i W hWw
        have hWm : W ∈ Ws := List.mem_of_getElem? hWw
        rw [Bool.and_eq_true, Bool.and_eq_true] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        have h4 : W.left.eval x ≤ P.eval x := by
          by_contra! hlt
          exact not_of_refutes h1 (holds_cons (by
            simp only [eval_addMul]; push_cast; linarith) hC)
        have h5 : ¬ Constraint.Holds (!W.halfOpen, P.addMul (-1) W.right) x := fun hc =>
          not_of_refutes h2 fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ hc) (hC d)
        have h6 : (P.addMul (-1) W.right).eval x = P.eval x - W.right.eval x := by
          simp only [eval_addMul]; push_cast; ring
        obtain ⟨t, ht, n, hn⟩ := hW W hWm _ h4
          (by
            by_contra! hlt
            exact h5 ⟨by linarith, fun _ => by linarith⟩)
          (fun hh => by
            by_contra! hle
            exact h5 ⟨by linarith, fun he => by simp [hh] at he⟩)
        exact ih (.trains C P W.trains) (hp W hWm) h3 hC t ht n hn
    · simp [check] at h
    · simp [check] at h
  | cut f T T' ih ih' =>
    rintro (C | ⟨C, P, ts⟩ | ⟨C, P, t, m⟩) hG h
    · rw [check, Bool.and_eq_true] at h
      intro hC
      rcases lt_or_ge 0 (f.eval x) with hf | hf
      · exact ih (.absurd _) trivial h.1 (holds_cons hf hC)
      · refine ih' (.absurd _) trivial h.2 fun d hd => ?_
        rcases List.mem_cons.mp hd with rfl | hd
        · refine ⟨?_, fun h => by simp at h⟩
          simp only [eval_addMul, Form.eval]
          push_cast; linarith
        · exact hC d hd
    · simp [check] at h
    · simp [check] at h
  | train lo ms T T' ih ih' =>
    rintro (C | ⟨C, P, _ | ⟨t, ts⟩⟩ | ⟨C, P, t, m⟩) hG h
    · simp [check] at h
    · simp [check] at h
    · rw [check, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      intro hC t' ht' n hmem
      rcases List.mem_cons.mp ht' with rfl | ht'
      · rcases lt_or_ge n lo with hlt | hge
        · refine not_of_refutes h1 (holds_cons ?_ hC)
          have h4 : (n : ℝ) ≤ (lo - 1 : ℤ) := by exact_mod_cast Int.le_sub_one_of_lt hlt
          have h5 := mul_le_mul_of_nonneg_right h4 (hG t' List.mem_cons_self)
          simp only [eval_rightForm]
          linarith [hmem.2]
        · exact ih (.from C P t' lo) (hG t' List.mem_cons_self) h2 hC n hge hmem
      · exact ih' (.trains C P ts) (fun t ht => hG t (List.mem_cons_of_mem _ ht)) h3 hC t' ht' n hmem
    · simp [check] at h
  | next T T' ih ih' =>
    rintro (C | ⟨C, P, ts⟩ | ⟨C, P, t, m⟩) hG h
    · simp [check] at h
    · simp [check] at h
    · rw [check, Bool.and_eq_true] at h
      intro hC n hn hmem
      rcases eq_or_lt_of_le hn with rfl | hlt
      · refine ih (.absurd _) trivial h.1 (holds_cons ?_ (holds_cons ?_ hC))
        · simp only [eval_leftForm]; linarith [hmem.1]
        · simp only [eval_rightForm]; linarith [hmem.2]
      · exact ih' (.from C P t (m + 1)) hG h.2 hC n hlt hmem
  | done =>
    rintro (C | ⟨C, P, _ | ⟨t, ts⟩⟩ | ⟨C, P, t, m⟩) hG h
    · simp [check] at h
    · intro _ t ht; simp at ht
    · simp [check] at h
    · simp [check] at h

/-- **Soundness.** If the checker accepts a certificate for the constraints `C`, then at no `x` that
satisfies `C` all windows are covered. -/
theorem not_covered_of_check {T : Tree} (h : check Ws T (.absurd C) = true)
    (hC : ∀ c ∈ C, c.Holds x) (hp : ∀ W ∈ Ws, ∀ t ∈ W.trains, 0 ≤ t.period.eval x) :
    ∃ W ∈ Ws, ¬ W.Covered x := by
  by_contra! hW
  exact holds_of_check hW hp T (.absurd C) trivial h hC

end Cover

end Paper3
