import PalFour

/-! A local test for a second palindrome. Digits outside the word are
    zero. Sparse words and words without singleton runs give the two cases. -/
namespace Spaced
open Middle Ordinary PalSteps
set_option maxHeartbeats 2300000
variable {x y i : Nat}

def Thin (x : Nat) : Prop := ∀ i, L (2*x) i+L x i≤1
def Thick (x : Nat) : Prop := ∀ i, L x i≤L (2*x) i+L x (i+1) ∧
    L (2*x) i+L x (i+1)≤L x i+1

theorem A.thin (a : A x y) : Thin x := by
  intro i;rw [←a i];exact digit y i

theorem B.thick (a : B x y) : Thick x := by
  intro i
  have := digit y (i+1)
  rw [←a.2 i]
  omega

theorem thinOK (h : P x) (c : Thin x) : P (3*x) := by
  have q : Quiet two (2*x) := by
    intro i _
    rw [columns h];have := c i;omega
  have s := (quietOK (twice h.1) q).2
  rw [step h] at s
  exact ⟨Nat.mul_pos (by decide) h.1,s⟩

theorem thickCarries (h : P x) (c : Thick x) (i : Nat) :
    lower two (2*x) (i+1)=L (2*x) i := by
  induction i with
  | zero =>
    have u : pair two (2*x) 0+lower two (2*x) 0 =
        2*lower two (2*x) 1+L (next 2 (2*x)) 0 := column two _ _
    rw [columns h,first0 h.1,first h,show lower two (2*x) 0=0 from rfl] at u
    rw [first0 h.1];change lower two (2*x) 1=0;omega
  | succ i ih =>
    have g : pair two (2*x) (i+1)+lower two (2*x) (i+1)=
        2*lower two (2*x) (i+2)+L (next 2 (2*x)) (i+1) := column two _ _
    rw [columns h,shift h.1,ih] at g
    have u := c i
    have v := digit (next 2 (2*x)) (i+1)
    rw [shift h.1]
    change lower two (2*x) (i+2)=L x i
    omega

theorem thickUpper (h : P x) (c : Thick x) (i : Nat) :
    upper two (2*x) i=L x i := by
  have w : W (2*x)=W x+1 := Shift.widthTimes two h.1
  by_cases t : i<W x
  · have u := thickCarries h c (W x-i)
    change lower two (2*x) (W (2*x)-i)=_
    rw [show W (2*x)-i=W x-i+1 by omega,u,
        show W x-i=W x-1-i+1 by omega,shift h.1]
    have y := equalEnds two h.2 i
    rw [high,reflected _ t] at y
    exact y
  by_cases r : i=W x
  · change lower two (2*x) (W (2*x)-i)=_
    rw [show W (2*x)-i=0+1 by omega,thickCarries h c,first0 h.1]
    exact (blank two (show W x≤i by omega)).symm
  rw [upZero two (show W (2*x)≤i by omega)]
  exact (blank two (show W x≤i by omega)).symm

theorem thickOK (h : P x) (c : Thick x) : P (3*x) := by
  have z : upper two (2*x) 0=1 := (thickUpper h c 0).trans (first h)
  have a := twice h.1
  rw [←step h]
  refine ⟨by unfold next;omega,fromEnds two ?_⟩
  intro i t
  rw [(grows two _ a).1,z] at t
  cases i with
  | zero =>
    rw [(grows two _ a).2 z]
    have g : pair two (2*x) 0+lower two (2*x) 0 =
        2*lower two (2*x) (0+1)+low two (next 2 (2*x)) 0 := column two _ _
    rw [columns h,thickCarries h c,first0 h.1,first h,show lower two (2*x) 0=0 from rfl] at g
    omega
  | succ i =>
    have g := high_column two (2*x) i (by omega)
    rw [columns h,z,thickUpper h c,thickUpper h c] at g
    have u : pair two (2*x) (i+1)+lower two (2*x) (i+1)=
        2*lower two (2*x) (i+2)+low two (next 2 (2*x)) (i+1) := column two _ _
    rw [columns h,thickCarries h c,thickCarries h c,shift h.1] at u
    omega

theorem localTest (h : P x) : P (3*x) ↔ Thin x ∨ Thick x := by
  constructor
  · intro p
    exact (branches h p).imp A.thin B.thick
  exact fun s => s.elim (thinOK h) (thickOK h)

end Spaced
