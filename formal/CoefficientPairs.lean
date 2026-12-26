import CoefficientDigits

/-!
A palindrome formed when the coefficient grows has a rigid predecessor.
Every opposite pair is equal, or is made of the two extreme digits.
-/
namespace Maximum.Aux
open Middle (width low high)
variable {b : Nat} (hb : 1 < b)

/-- Read w, the current low output digit, with its low carry-in c
and the carry h leaving the high column at the same depth. -/
def Stable (b w c h : Nat) : Prop :=
  w+1 = c+h ∨ w+1 = c+h+(b-1)

theorem move {x y w z c d h k : Nat} (base : 1 < b)
    (xs : x < b) (ys : y < b) (zs : z < b) (kd : k ≤ 1) (hd : h ≤ 1) (dd : d ≤ 1)
    (now : Stable b w c h)
    (lo : x + (b-1) + c = b*d + w + y)
    (hi : y + (b-1) + k = b*h + z + x) :
    (x = y ∨ x+1 = b ∧ y = 0 ∨ y+1 = b ∧ x = 0) ∧ Stable b z d k := by
  unfold Stable at *
  rcases (show h = 0 ∨ h = 1 by omega) with e|e <;>
    rcases (show d = 0 ∨ d = 1 by omega) with f|f <;>
    simp only [e, f, Nat.mul_one, Nat.mul_zero] at * <;> omega

theorem extremes {u : Nat} (pal : advance hb u = Ordinary.rev b (advance hb u))
    (up : width hb (advance hb u) = width hb u+1)
    {i : Nat} (limit : i < width hb u) :
    low hb u i = high hb u i ∨ low hb u i+1 = b ∧ high hb u i = 0 ∨
    high hb u i+1 = b ∧ low hb u i = 0 := by
  have a := terminal hb u
  have last : right hb u 0 = 1 := by unfold right; rw [Nat.sub_zero]; omega
  have first : low hb (advance hb u) 0 = 1 := by
    have e : low hb (advance hb u) 0 = high hb (advance hb u) 0 :=
      congrArg (fun w => Middle.atPos w 0) ((Ordinary.palindrome hb _).mp pal)
    exact e.trans (a.2 (by omega))
  let ok := fun j => Stable b (low hb (advance hb u) j) (carry hb u j) (right hb u j)
  have step (j : Nat) (lt : j < width hb u) (v : ok j) :
      (low hb u j = high hb u j ∨ low hb u j+1 = b ∧ high hb u j = 0 ∨
        high hb u j+1 = b ∧ low hb u j = 0) ∧ ok (j+1) := by
    have hi := columns hb lt pal
    rw [last] at hi
    exact move hb (Middle.small hb _ _) (Middle.small hb _ _) (Middle.small hb _ _)
      (bit hb u _) (bit hb u _) (bit hb u _) v (column hb u lt) hi
  have state : ok i := by
    induction i with
    | zero => unfold ok Stable; rw [first,last,carry]; omega
    | succ i ih => exact (step i (by omega) (ih (by omega))).2
  exact (step i limit state).1

#print axioms Maximum.Aux.extremes
end Maximum.Aux
