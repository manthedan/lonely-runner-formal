module

public import CoprimeThirds.Definitions
public import CoprimeThirds.PrimitiveRemoval

/-! Encode a directed sum equation in a symmetric set. The positive layers
lie in [n,4n), so three positive labels never wrap around 13n. -/

@[expose] public section
namespace CoprimeThirds.Lift
open Finset

variable {n : ℕ} [NeZero n] (A : Finset (ZMod n))

def layer := (Ico n (4*n)).filter fun x : ℕ => (x : ZMod n) ∈ A

def labels := layer A ∪ (layer A).image (13*n - ·)

omit [NeZero n] in
lemma bounds {x : ℕ} (h : x ∈ layer A) : n ≤ x ∧ x < 4*n :=
  mem_Ico.mp (mem_filter.mp h).1

lemma positive : PositiveSymmetric (13*n) (labels A) := by
  intro x hx
  have hn := NeZero.pos n
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨_,_⟩ := bounds A hx
    exact ⟨by omega, by omega, mem_union_right _ (mem_image_of_mem _ hx)⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨_,_⟩ := bounds A hy
  exact ⟨by omega, by omega, mem_union_left _ (by rwa [show 13*n-(13*n-y)=y by omega])⟩

def orientations (m : ℕ) (xy : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  let (x,y) := xy
  {(x,y),(m-x,m-y),(x,m-(x+y)),(m-(x+y),x),(m-x,x+y),(x+y,m-x)}

lemma orient_size (m : ℕ) (xy : ℕ × ℕ) : #(orientations m xy) ≤ 6 := by
  rcases xy with ⟨x,y⟩
  simp only [orientations]
  repeat' apply (card_insert_le _ _).trans; apply Nat.add_le_add_right
  simp

set_option maxHeartbeats 600000 in
lemma orient {v w : ℕ} (hv : v ∈ labels A) (hw : w ∈ labels A)
    (hs : (v+w) % (13*n) ∈ labels A) :
    ∃ x ∈ layer A, ∃ y ∈ layer A, x+y ∈ layer A ∧ (v,w) ∈ orientations (13*n) (x,y) := by
  have hn := NeZero.pos n
  have hv' := (positive A v hv).2.1
  have hw' := (positive A w hw).2.1
  have he : (v+w) % (13*n) = v+w ∨ (v+w) % (13*n) = v+w-13*n := by
    by_cases h : v+w < 13*n
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · exact Or.inr (by rw [Nat.mod_eq_sub_mod (by omega : 13*n ≤ v+w), Nat.mod_eq_of_lt (by omega)])
  rcases mem_union.mp hv with hv|hv <;> rcases mem_union.mp hw with hw|hw <;>
    rcases mem_union.mp hs with hs|hs
  all_goals
    try obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    try obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    try obtain ⟨c,hc,hc'⟩ := mem_image.mp hs
    try have := bounds A hv
    try have := bounds A hw
    try have := bounds A hs
    try have := bounds A ha
    try have := bounds A hb
    try have := bounds A hc
    try omega
  · exact ⟨v,hv,w,hw,by rwa [show (v+w)%(13*n) = v+w by omega] at hs,by simp [orientations]⟩
  · refine ⟨b,hb,_,hs,?_,?_⟩
    · convert hv using 1; omega
    · simp only [orientations,mem_insert,mem_singleton,Prod.mk.injEq]
      right; right; right; right; right; constructor <;> first | trivial | omega
  · refine ⟨v,hv,c,hc,?_,?_⟩
    · convert hb using 1; omega
    · simp only [orientations,mem_insert,mem_singleton,Prod.mk.injEq]
      right; right; left; constructor <;> first | trivial | omega
  · refine ⟨a,ha,_,hs,?_,?_⟩
    · convert hw using 1; omega
    · simp only [orientations,mem_insert,mem_singleton,Prod.mk.injEq]
      right; right; right; right; left; constructor <;> first | trivial | omega
  · refine ⟨w,hw,c,hc,?_,?_⟩
    · convert ha using 1; omega
    · simp only [orientations,mem_insert,mem_singleton,Prod.mk.injEq]
      right; right; right; left; constructor <;> first | trivial | omega
  · exact ⟨a,ha,b,hb,by convert hc using 1; omega,by simp [orientations]⟩

end CoprimeThirds.Lift
