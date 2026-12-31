import GaugeColumns

namespace DecimalRead.Refinement
open Guard.Budget (ten highEq lowEq hiBound qBound)
open Middle (pair upper lower high low)
set_option maxHeartbeats 2000000
variable {x y i j k d m r t : Nat}

/-- A finite word is represented by a function with zeros past the cut.
The two readings of the true number may overlap. -/
abbrev Word := Nat → Nat
def trim (d : Nat) (q : Word) : Word := fun i => if i<d then q i else 0
def read (x d : Nat) := trim d (pair ten x)

theorem shorter (x : Nat) (h : m≤d) : trim m (read x d) = read x m := by
  funext i
  by_cases b : i<m
  · simp only [read,trim,b,show i<d by omega,↓reduceIte]
  simp only [read,trim,b,↓reduceIte]

theorem inside (x : Nat) (h : j<d) : read x d j = pair ten x j := ite_eq_left h

def down (q : Word) : Nat → Nat
  | 0 => 0
  | i+1 => (q i+down q i)/10

def upFrom (q : Word) (h : Nat) (j : Nat) : Nat → Nat
  | 0 => h
  | r+1 => (q j+upFrom q h (j+1) r)/10

/-- Carry at a shallower cut m, given the carry h at depth d. -/
def carry (q : Word) (d h m : Nat) := upFrom q h m (d-m)

theorem lower_eq (x : Nat) (h : j≤d) : down (read x d) j = lower ten x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [down,inside x h,ih (by omega),(lowEq x j).1]

theorem upper_eq (hx : 0<x) (h : j+r=d) :
    upFrom (read x d) (upper ten x d) j r = upper ten x j := by
  induction r generalizing j with
  | zero => rw [upFrom,show d=j by omega]
  | succ r ih =>
    rw [upFrom,inside x (by omega),ih (by omega),(highEq x j hx).1]

theorem project (hx : 0<x) (h : m≤d) :
    carry (read x d) d (upper ten x d) m = upper ten x m :=
  upper_eq hx (Nat.add_sub_of_le h)

def left (q : Word) (d h i : Nat) :=
  let e := carry q d h 0
  if i<e then 1 else (q (i-e)+carry q d h (i-e+1))%10

def right (q : Word) (i : Nat) := (q i+down q i)%10

theorem left_eq (hx : 0<x) (l : i<d) :
    left (read x d) d (upper ten x d) i = high ten (T x) i := by
  unfold left
  rw [project hx (Nat.zero_le _)]
  dsimp only
  split
  · rename_i u
    have := hiBound x 0
    rw [show i=0 by omega]
    exact ((Middle.grows ten x hx).2 (by omega)).symm
  · rename_i u
    rw [inside x (by omega),project hx (by omega),←(highEq x (i-upper ten x 0) hx).2,
      Nat.sub_add_cancel (by omega)]

theorem right_eq (x : Nat) (l : i<d) :
    right (read x d) i = low ten (T x) i := by
  rw [right,inside x l,lower_eq x (by omega)]
  exact (lowEq x i).2.symm

/-- Form only the first m successor sums. No value at depth d is invented. -/
def successor (q : Word) (d h m : Nat) : Word :=
  trim m (fun i => right q i + left q d h i)

def aligned (q : Word) (d h : Nat) : Prop :=
  ∀ i, i<d → right q i = left q d h i

theorem successor_eq (hx : 0<x) (h : m≤d) :
    successor (read x d) d (upper ten x d) m = read (T x) m := by
  funext i
  unfold successor read trim
  split
  · rename_i l
    have a : i<d := by omega
    change right (read x d) i + left (read x d) d (upper ten x d) i = _
    rw [right_eq x a,left_eq hx a]
    rfl
  rfl

theorem marked (hx : 0<x) (pal : T x = Ordinary.rev 10 (T x)) (d : Nat) :
    aligned (read x d) d (upper ten x d) := by
  intro i h
  rw [right_eq x h,left_eq hx h]
  exact congrArg (fun v => Middle.atPos v i) ((Ordinary.palindrome ten _).mp pal)

end DecimalRead.Refinement
