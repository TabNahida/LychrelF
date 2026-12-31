import CompassPath

namespace DecimalRead.Compass
open Guard.Budget (ten)
open Middle (high low)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def verify : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | i, x, n+1 => G x == rise i && verify (nextPhase i) (T x) n

theorem phase_add (i t : Nat) : phase (nextPhase i) t = phase i (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg nextPhase ih

theorem follows_check {x i n : Nat} (p : 0<x) (h : i<79) (e : verify i x n = true) :
    follows i x n := by
  refine ⟨p,h,?_⟩
  induction n generalizing i x with
  | zero => intro t lt; omega
  | succ n ih =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at e
    intro t lt
    cases t with
    | zero => exact e.1
    | succ t =>
      have a := ih (pos p) (root h).1 e.2 t (by omega)
      rw [DecimalRead.along] at a
      rw [phase_add] at a
      exact a

def shared (x : Nat) : Bool :=
  high ten x 0 == 1 && high ten x 1 == 0 && low ten x 0 == 0 && low ten x 1 == 5

theorem exampleA : follows 4 56919999352210400 80 :=
  follows_check (by decide) (by decide) (by decide +kernel)

theorem exampleB : follows 31 129099971130700 80 :=
  follows_check (by decide) (by decide) (by decide +kernel)

theorem ambiguous :
    shared (O 56919999352210400 18) = true ∧
    shared (O 129099971130700 18) = true ∧
    O 56919999352210400 18 = 1046674074222471366650 ∧
    O 129099971130700 18 = 1050779806757597978050 ∧
    phase 4 18 = 2 ∧ phase 31 18 = 38 := by decide +kernel

end DecimalRead.Compass
