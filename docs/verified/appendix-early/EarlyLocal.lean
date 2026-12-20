import EarlyNine

/-! The digits of the ninth output come in runs of at least four
ones. The adjacent sums therefore have only a few possible triples.
Two successive ones among those sums detect precisely a distance
of five between ones in the first word. -/
namespace FourPhase.Early

abbrev D := delay
def counts (f : Seq) := adj (quad f)
def NoFive (f : Seq) := ∀ i, f i + f (i+5) ≤ 1

def Local (a b c : Nat) : Prop :=
    (b=0 ∧ a≤1 ∧ c≤1) ∨
    (b=1 ∧ ((a=2 ∧ c≤1) ∨ (a≤1 ∧ c=2))) ∨
    (b=2 ∧ ((a=2 ∧ 1≤c ∧ c≤2) ∨ (1≤a ∧ a≤2 ∧ c=2)))

theorem quad_eq (f : Seq) (j : Nat) :
    quad f j = f j + D f j + D (D f) j + D (D (D f)) j := by
  cases j <;> simp only [D,quad,tri,delay] <;> omega

theorem prev_eq (f : Seq) (j : Nat) :
    D (quad f) j = D f j + D (D f) j + D (D (D f)) j + D (D (D (D f))) j := by
  cases j
  · rfl
  · exact quad_eq ..

theorem prev2_eq (f : Seq) (j : Nat) :
    D (D (quad f)) j = D (D f) j + D (D (D f)) j + D (D (D (D f))) j + D (D (D (D (D f)))) j := by
  cases j
  · rfl
  · exact prev_eq ..

theorem future (f : Seq) (j : Nat) :
    quad f (j+1) = f (j+1) + f j + D f j + D (D f) j := quad_eq f (j+1)

theorem positions (f : Seq) (j : Nat) :
    counts f j = quad f j + D (quad f) j ∧
    counts f (j+1) = quad f (j+1) + quad f j ∧
    D (counts f) j = D (quad f) j + D (D (quad f)) j := by
  cases j <;> exact ⟨rfl,rfl,rfl⟩

theorem neighbourhood {f : Seq} (w : Wide f) (j : Nat) :
    Local (D (counts f) j) (counts f j) (counts f (j+1)) := by
  have a := positions f j
  have := quad_eq f j
  have := prev_eq f j
  have := prev2_eq f j
  have := future f j
  have := w j
  have := w (j+1)
  have : D (quad f) j ≤ 1 := delayed w j
  have : D (D (quad f)) j ≤ 1 := delayed (delayed w) j
  unfold Local
  by_cases h : D f j = 0
  · by_cases l : D (D f) j = 0
    · by_cases k : D (D (D f)) j = 0 <;> omega
    · omega
  · omega

theorem crossing {f : Seq} (w : Wide f) (j : Nat) :
    counts f j=1 ∧ counts f (j+1)=1 ↔ D (D (D (D f))) j=1 ∧ f (j+1)=1 := by
  have := positions f j
  have := quad_eq f j
  have := prev_eq f j
  have := future f j
  have := w j
  have := w (j+1)
  have : D (quad f) j ≤ 1 := delayed w j
  omega

theorem spaced {f : Seq} (w : Wide f) :
    NoFive f ↔ ∀ j, ¬(counts f j=1 ∧ counts f (j+1)=1) := by
  have b := (simple_wide w).1
  constructor
  · intro h j e
    have a := (crossing w j).mp e
    by_cases m : 4 ≤ j
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le m
      rw [Nat.add_comm 4] at a
      exact absurd (h i) (by
        change f i=1 ∧ f (i+5)=1 at a
        omega)
    · rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
        simp [D,delay] at a
  · intro h j
    have z := mt (crossing w (j+4)).mpr (h _)
    change ¬ (f j=1 ∧ f (j+5)=1) at z
    have := b j
    have := b (j+5)
    omega

#print axioms FourPhase.Early.neighbourhood
#print axioms FourPhase.Early.crossing
#print axioms FourPhase.Early.spaced
end FourPhase.Early
