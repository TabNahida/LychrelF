import DawnExamples
import DawnTriple

namespace DecimalRead.Back
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- A growing palindrome at or after addition 29 forces a block
starting at that addition. No assumption about earlier visits is needed. -/
theorem late_record (hx : 0<x) (age : 28≤n) (h : Visit (O x n)) (d : G (O x n)=1) :
    bits (O x n) 35=18611475794 ∧
    ∀ i, i≤24 → (O x (n+1+i)=Ordinary.rev 10 (O x (n+1+i)) ↔ i≤2) := by
  obtain ⟨s,p,q,r⟩ := future (at_pos hx n) h d (late hx age h d)
  refine ⟨s,fun i hi => ?_⟩
  by_cases a : i≤2
  · refine iff_of_true ?_ a
    have e : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases e with e|e|e
    · subst i; exact h
    · subst i; exact p
    · subst i; exact q
  refine iff_of_false ?_ a
  have f := r (i-2) (by omega) (by omega)
  rw [show n+1+i=(n+3)+(i-2) by omega,←shift]
  exact f

/-- Spacing of the 35-bit starts as binary words alone.
The one remaining proper overlap has length two. -/
theorem overlap : ((List.range 34).filter (fun t =>
    18611475794 % 2^(34-t) == 18611475794 / 2^(t+1))) = [32] := by decide +kernel

end DecimalRead.Back
