import PalChain
import ShiftClock

/-! Palindromes sampled every two binary reverse-and-add steps.
    Multiplication by three admits two symmetric coefficient lists. -/
namespace Spaced
open Middle Ordinary PalSteps
set_option maxHeartbeats 2400000
abbrev two : 1<(2:Nat) := by decide
abbrev L (x i : Nat) := low two x i
abbrev W (x : Nat) := Middle.width two x
abbrev P (x : Nat) := Alive 2 x
abbrev First (x : Nat) := L x 1

/-- A times the word has polynomial factor 1+z. -/
def A (x y : Nat) := ∀ i, L y i=L (2*x) i+L x i

/-- B times the word has polynomial factor 1-z+z^2. -/
def B (x y : Nat) := L y 0=1 ∧ ∀ i, L y (i+1)+L x i=L (2*x) i+L x (i+1)

variable {x y z w v i n : Nat}

theorem digit (x i : Nat) : L x i≤1 := Nat.le_of_lt_succ (small two _ _)
theorem first (h : P x) : L x 0=1 := by
  have := digit x 0
  have : 0<L x 0 := h.lead two
  omega

theorem shift (p : 0<x) (i : Nat) : L (2*x) (i+1)=L x i := Shift.lowMore two p _
theorem first0 (p : 0<x) : L (2*x) 0=0 := Shift.zeroLast two p

theorem columns (h : P x) (i : Nat) :
    pair two (2*x) i=L (2*x) i+L x i := by
  rw [pair,Shift.highMore two h.1,equalEnds two h.2]

theorem step (h : P x) : next 2 (2*x)=3*x := by
  have q : rev 2 (2*x)=x := by
    rw [←ColumnTape.opposite two,Shift.widthTimes two h.1]
    have g : high two x (W x)=0 := by
      rw [equalEnds two h.2];exact blank two (Nat.le_refl _)
    rw [ColumnTape.shift,Shift.highMore two h.1,g,Nat.mul_zero,Nat.add_zero]
    apply Eq.trans _ ((ColumnTape.opposite two x).trans h.2)
    apply ColumnTape.equal
    intro i _
    exact Shift.highMore two h.1 i
  rw [next,q];omega

theorem twoSteps (h : P x) : orbit 2 x 2=3*x := by
  have a : orbit 2 x 1=2*x := by
    change x+rev 2 x=2*x;rw [h.2];omega
  change next 2 (orbit 2 x 1)=_
  rw [a,step h]

theorem stable (h : P x) (p : P (3*x)) (z : upper two (2*x) 0=0) : A x (3*x) := by
  have k : rev 2 (next 2 (2*x))=next 2 (2*x) := by rw [step h];exact p.2
  have g := (grows two (2*x) (Nat.mul_pos (by decide) h.1)).1
  rw [z,Nat.add_zero,step h] at g
  intro i
  by_cases a : i<W (2*x)
  · rw [←columns h,←still z k i a,step h]
  have d : W (2*x)=W x+1 := Shift.widthTimes two h.1
  change W (3*x)=W (2*x) at g
  exact (blank two (show W (3*x)≤i by omega)).trans (by
    unfold L;rw [blank two (show W (2*x)≤i by omega),blank two (show W x≤i by omega)])

theorem inflated (h : P x) (p : P (3*x)) (z : upper two (2*x) 0=1) : B x (3*x) := by
  refine ⟨first p,?_⟩
  have a : 0<2*x := Nat.mul_pos (by decide) h.1
  have eq (i : Nat) (t : i<W (2*x)) :
      (upper two (2*x) i=L x i ∧ lower two (2*x) (i+1)=L (2*x) i) →
      (upper two (2*x) (i+1)=L x (i+1) ∧ lower two (2*x) (i+2)=L (2*x) (i+1)) ∧
      L (3*x) (i+1)+L x i=L (2*x) i+L x (i+1) := by
    rintro ⟨u,v⟩
    have highEq := high_column two (2*x) i t
    have lowEq : pair two (2*x) (i+1)+lower two (2*x) (i+1)=
        2*lower two (2*x) (i+2)+L (next 2 (2*x)) (i+1) := column two _ _
    rw [columns h,z,step h,equalEnds two p.2,u] at highEq
    rw [columns h,v,step h,shift h.1] at lowEq
    rw [shift h.1]
    have e : upper two (2*x) (i+1)≤1 := bit_bound two _ _
    have f := digit x (i+1)
    change L (2*x) i+L x i+upper two (2*x) (i+1)=2*L x i+L (3*x) (i+1) at highEq
    omega
  have inv (i : Nat) (t : i≤W (2*x)) :
      upper two (2*x) i=L x i ∧ lower two (2*x) (i+1)=L (2*x) i := by
    induction i with
    | zero =>
      refine ⟨z.trans (first h).symm,?_⟩
      have c : pair two (2*x) 0+lower two (2*x) 0 =
          2*lower two (2*x) 1+L (next 2 (2*x)) 0 := column two _ _
      rw [columns h,first0 h.1,first h,show lower two (2*x) 0=0 from rfl] at c
      rw [first0 h.1];change lower two (2*x) 1=0;omega
    | succ i ih => exact (eq i t (ih (by omega))).1
  intro i
  by_cases lt : i<W (2*x)
  · exact (eq i lt (inv i (by omega))).2
  have d : W (2*x)=W x+1 := Shift.widthTimes two h.1
  have g : W (3*x)=W (2*x)+1 := by rw [←step h];exact (grows two _ a).1.trans (by rw [z])
  unfold L
  rw [blank two (show W (3*x)≤i+1 by omega),blank two (show W x≤i by omega),
    blank two (show W (2*x)≤i by omega),blank two (show W x≤i+1 by omega)]

theorem branches (h : P x) (p : P (3*x)) : A x (3*x) ∨ B x (3*x) := by
  have g : upper two (2*x) 0≤1 := bit_bound two _ _
  by_cases z : upper two (2*x) 0=0
  · exact .inl (stable h p z)
  exact .inr (inflated h p (by omega))

end Spaced
