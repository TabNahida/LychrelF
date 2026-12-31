import GaugeOrbit

namespace DecimalRead
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- A computation of equality on a finite interval, used for sharp examples. -/
def checkRun (f : Nat → Nat) (x y n : Nat) :=
  each n (fun i => f (O x i) == f (O y i))

theorem checked {f : Nat → Nat} (h : checkRun f x y n = true) : Same f x y n :=
  fun _ hi => eq_of_beq (extract (f:=fun i => f (O x i)==f (O y i)) h hi)

theorem growth_eight :
    Same G 549 609 8 ∧ A 549 ≠ A 609 ∧ L (T 549) ≠ L (T 609) :=
  ⟨checked (by decide +kernel), by decide +kernel⟩

theorem growth_nine : Same G 126 156 9 ∧ H (T 126) ≠ H (T 156) :=
  ⟨checked (by decide +kernel), by decide +kernel⟩

theorem leading_six : Same H 10 10989 6 ∧ G 10 ≠ G 10989 :=
  ⟨checked (by decide +kernel), by decide +kernel⟩

theorem leading_nine :
    Same H 100311 1901590 9 ∧ L 100311 ≠ L 1901590 ∧ A 100311 ≠ A 1901590 :=
  ⟨checked (by decide +kernel), by decide +kernel⟩

theorem last_two : Same L 18 158 2 ∧ A 18 = A 158 ∧ G 18 ≠ G 158 :=
  ⟨checked (by decide +kernel), by decide +kernel⟩

theorem last_one : L 10 = L 20 ∧ H 10 ≠ H 20 ∧ A 10 ≠ A 20 := by decide +kernel

/-- The same sums at time zero give identical orbits from time one on.
Even an infinite growth record cannot recover the initial units digit. -/
theorem loss : (∀ n, Same G 12 21 n) ∧ H 12 ≠ H 21 ∧ L 12 ≠ L 21 := by
  refine ⟨?_,by decide +kernel⟩
  intro n i _
  cases i with
  | zero => decide +kernel
  | succ i =>
    rw [←along,←along,show T 12 = T 21 by decide +kernel]

end DecimalRead
