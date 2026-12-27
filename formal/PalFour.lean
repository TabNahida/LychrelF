import PalSpacing

/-! The two possible factors alternate. Their product has just two
    coefficients, at positions zero and three. -/
namespace Spaced
open Middle Ordinary PalSteps
set_option maxHeartbeats 1800000
variable {x y z v w : Nat}

theorem A.changes (a : A x y) (h : P x) : L x 1=0 ∧ L y 1=1 := by
  have u := a 1
  rw [shift h.1 0,first h] at u
  have := digit y 1
  omega

theorem B.changes (a : B x y) (h : P x) : L x 1=1 ∧ L y 1=0 := by
  have u := a.2 0
  rw [first0 h.1,first h] at u
  have := digit x 1
  change L y 1+1=0+L x 1 at u
  omega

theorem twice (p : 0<x) : 0<2*x := Nat.mul_pos (by decide) p

theorem A.pad (a : A x y) (p : 0<x) (q : 0<y) : A (2*x) (2*y) := by
  intro i
  cases i with
  | zero => rw [first0 p,first0 q,first0 (twice p)]
  | succ i => rw [shift p,shift q,shift (twice p),a]

theorem B.symm (a : B x y) (h : P x) (i : Nat) :
    L y i + L (2*x) i=L (2*(2*x)) i+L x i := by
  cases i with
  | zero => rw [first0 h.1,first0 (twice h.1),first h,a.1]
  | succ i => rw [shift h.1,shift (twice h.1),a.2]

def packet (x z : Nat) := ∀ i, L z i=L x i+L (2*(2*(2*x))) i

theorem ab (h : P x) (k : P y) (a : A x y) (b : B y z) : packet x z := by
  intro i
  cases i with
  | zero => rw [first0 (twice (twice h.1)),first h,b.1]
  | succ i =>
    have s := a (i+1)
    rw [shift h.1] at s
    have t := b.2 i
    rw [a.pad h.1 k.1 i,a i] at t
    rw [shift (twice (twice h.1))]
    omega

theorem ba (h : P x) (k : P y) (a : B x y) (b : A y z) : packet x z := by
  intro i
  rw [b]
  cases i with
  | zero => rw [first0 (twice (twice h.1)),first0 k.1,a.1,first h]
  | succ i =>
    have s := a.symm h i
    have t := a.2 i
    rw [shift k.1,shift (twice (twice h.1))]
    omega

theorem nine (h : P x) (k : P (3*x)) (l : P (3*(3*x))) : packet x (3*(3*x)) := by
  rcases branches h k with a|a <;> rcases branches k l with b|b
  · have := a.changes h;have := b.changes k;omega
  · exact ab h k a b
  · exact ba h k a b
  · have := a.changes h;have := b.changes k;omega

theorem packet.low (g : packet x z) (h : P x) : L z 3=L x 3+1 := by
  have f := g 3
  rw [shift (twice (twice h.1)) 2,shift (twice h.1) 1,shift h.1 0,first h] at f
  exact f

theorem impossible (h : P x) (k : P (3*x)) (l : P (3*(3*x)))
    (m : P (3*(3*(3*x)))) (n : P (3*(3*(3*(3*x))))) : False := by
  have a := (nine h k l).low h
  have b := (nine l m n).low l
  have := digit (3*(3*(3*(3*x)))) 3
  omega

theorem four (h : P x) (k : P (orbit 2 x 2)) (l : P (orbit 2 x 4)) (m : P (orbit 2 x 6)) :
    ¬ P (orbit 2 x 8) := by
  intro n
  rw [show 8=6+2 from rfl,runAfter,twoSteps m] at n
  have e : orbit 2 x 6=3*orbit 2 x 4 := by
    rw [show 6=4+2 from rfl,runAfter,twoSteps l]
  have f : orbit 2 x 4=3*orbit 2 x 2 := by
    rw [show 4=2+2 from rfl,runAfter,twoSteps k]
  rw [e] at m n
  rw [f] at l m n
  rw [twoSteps h] at k l m n
  exact impossible h k l m n

theorem sharp : P 1 ∧ P (orbit 2 1 2) ∧ P (orbit 2 1 4) ∧ P (orbit 2 1 6) := by
  unfold P Alive
  decide +kernel

end Spaced
