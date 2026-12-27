import PalLocal

/-! A test for all starts attaining four palindromes at spacing two. -/
namespace Spaced
open Middle Ordinary PalSteps
set_option maxHeartbeats 1800000
variable {x y z : Nat}

def Apart (x : Nat) := ∀ i, L x i+L (2*(2*(2*x))) i≤1

theorem packet.apart (p : packet x y) : Apart x := by
  intro i
  rw [←p i];exact digit y i

theorem extension (h : P x) (k : P (3*x)) (c : Apart x) : P (3*(3*x)) := by
  have f (i : Nat) : L x (i+1)+L (2*(2*x)) i≤1 := by
    have := c (i+1)
    rw [shift (twice (twice h.1))] at this
    exact this
  rcases branches h k with a|b
  · apply thickOK k
    intro i
    rw [a.pad h.1 k.1 i,a (i+1),shift h.1,a i]
    have := f i
    omega
  · apply thinOK k
    intro i
    cases i with
    | zero => rw [first0 k.1,first k];omega
    | succ i =>
      rw [shift k.1]
      have s := b.symm h i
      have t := b.2 i
      have := f i
      omega

theorem three (h : P x) (k : P (3*x)) : P (3*(3*x)) ↔ Apart x :=
  ⟨fun l => (nine h k l).apart,extension h k⟩

theorem classification (h : P x) :
    P (orbit 2 x 2) ∧ P (orbit 2 x 4) ∧ P (orbit 2 x 6) ↔
    (Thin x ∨ Thick x) ∧ Apart x ∧ Apart (3*x) := by
  have u := twoSteps h
  constructor
  · rintro ⟨k,l,m⟩
    have e : orbit 2 x 6=3*orbit 2 x 4 := by
      rw [show 6=4+2 from rfl,runAfter,twoSteps l]
    have f : orbit 2 x 4=3*orbit 2 x 2 := by
      rw [show 4=2+2 from rfl,runAfter,twoSteps k]
    rw [e,f,u] at m
    rw [f,u] at l
    rw [u] at k
    exact ⟨(localTest h).mp k,(three h k).mp l,(three k l).mp m⟩
  · rintro ⟨a,b,c⟩
    have k := (localTest h).mpr a
    have l := extension h k b
    have m := extension k l c
    rw [show 6=4+2 from rfl,runAfter,show 4=2+2 from rfl,runAfter,u,twoSteps k,twoSteps l]
    exact ⟨k,l,m⟩

end Spaced
