import SignalOrbit

namespace DecimalSignal
open DecimalStrip (Gate Cell)
set_option maxHeartbeats 800000
variable {d s t q r h l i j k n m x : Nat} {u v f : Nat → Nat}

open DecimalStrip (ten W O cut)
open Middle (high low next)

def Aligned (d : Nat) (a : Gate) :=
  (a.a=1 ∧ a.c=0) ∨ (d=10 ∧ a.a=2 ∧ a.c=1)

theorem propagation {a b : Gate} (p : d=1 ∨ d=10) (e : Aligned d a)
    (f : b.good d) (c : Cell d a b q h l) : Aligned d b ↔ h=l := by
  obtain ⟨_,_,_,s,t⟩ := c
  unfold Aligned at *
  obtain ⟨m,n⟩ := f
  rcases p with rfl|rfl <;> rcases (show b.c=0 ∨ b.c=1 by omega) with u|u <;> omega

def Calm (x j : Nat) := Aligned (DecimalStrip.factor x) (cut x j)

theorem edge (p : 0<x) : Calm x 0 := by
  have e := (Middle.grows ten x p).2
  unfold Calm
  left
  have r := Middle.bit ten (n:=x) (j:=0)
  constructor
  · unfold cut; dsimp only
    split
    · next h => rw [e h];omega
    omega
  rfl

theorem read (r : j<W x) (a : Calm x j) :
    Calm x (j+1) ↔ high ten (next 10 x) j=low ten (next 10 x) j :=
  propagation (DecimalStrip.factor_cases x) a (DecimalStrip.valid _ _)
    (DecimalStrip.at_cell r)

theorem prefix_eq (p : 0<x) (r : n≤W x) :
    (∀ j, j≤n → Calm x j) ↔
    ∀ i, i<n → high ten (next 10 x) i=low ten (next 10 x) i := by
  constructor
  · intro e i h
    exact (read (by omega) (e i (by omega))).mp (e (i+1) h)
  intro h j l
  induction j with
  | zero => exact edge p
  | succ j ih => exact (read (by omega) (ih (by omega))).mpr (h _ l)

theorem warning (a : At x j) : ¬ Calm x j := by
  obtain ⟨s,t,e⟩ := a
  unfold Calm
  rw [e]
  unfold Aligned neutral
  dsimp only
  rcases DecimalStrip.factor_cases x with f|f <;> rw [f] <;> omega

/-- A single neutral cut anywhere within the input certifies the next
output. There is no assumption about a digit pair on either side of it. -/
theorem single (p : 0<x) (r : j≤W x) (a : At x j) :
    next 10 x ≠ Ordinary.rev 10 (next 10 x) := by
  intro f
  apply warning a
  apply (prefix_eq p r).mpr _ j (by omega)
  intro i _
  exact congrArg (fun w => Middle.atPos w i)
    ((Ordinary.palindrome ten _).mp f).symm

/-- The depth may change unrestrictedly at every step. -/
theorem moving (p : 0<x) (a : ∀ i, ∃ j, j≤W (O x i) ∧ At (O x i) j)
    (i : Nat) (h : 0<i) : O x i ≠ Ordinary.rev 10 (O x i) := by
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨j,r,b⟩ := a i
    exact single (DecimalStrip.pos p i) r b

theorem strict_moving (p : 0<x) (start : x≠Ordinary.rev 10 x)
    (a : ∀ i, ∃ j, j≤W (O x i) ∧ At (O x i) j) : Coded.Lychrel ten x := by
  apply (Ordinary.equivalence ten x).mpr
  refine ⟨p,fun i => ?_⟩
  cases i with
  | zero => exact start
  | succ i => exact moving p a _ (by omega)

end DecimalSignal
