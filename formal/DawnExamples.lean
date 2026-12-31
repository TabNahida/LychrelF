import DawnProfile

namespace DecimalRead.Back
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

def shortStart : Nat := 17090032000000000000020600002212919282335405694399069190
def boundary : Nat := 120004000001270000000100001960749427770499997054962891

theorem sharp :
    Visit (O shortStart 27) ∧ G (O shortStart 27)=1 ∧
    T (O shortStart 27)=111101111000000000000001111111111111111111100000000000000111101111 ∧
    ¬endSix (high ten (T (O shortStart 27))) ∧
    Visit (O shortStart 28) ∧ Visit (O shortStart 29) ∧ Visit (O shortStart 30) := by
  unfold Visit endSix
  decide +kernel

/-- A non-vacuous instance, with no earlier palindrome. -/
theorem at_bound :
    Visit (O boundary 28) ∧ G (O boundary 28)=1 ∧
    T (O boundary 28)=121000000000001210001222100000000000001222100012100000000000121 := by
  unfold Visit
  decide +kernel

theorem first (t : Nat) (a : t≤28) :
    O boundary t ≠ Ordinary.rev 10 (O boundary t) := by
  have good : each 29 (fun n => O boundary n != Ordinary.rev 10 (O boundary n))=true := by
    decide +kernel
  simpa only [bne_iff_ne] using extract good (show t<29 by omega)

end DecimalRead.Back
