import DecimalPhaseLoop

/-! Two sums do not determine the pattern, even with literal matches. -/
namespace DecimalPhase
open Guard.Budget (ten)
open Ordinary (orbit)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def sameEnds (x y : Nat) :=
  Middle.low ten x 0 = Middle.low ten y 0 ∧ Middle.low ten x 1 = Middle.low ten y 1 ∧
  Middle.high ten x 0 = Middle.high ten y 0 ∧ Middle.high ten x 1 = Middle.high ten y 1

instance (x y : Nat) : Decidable (sameEnds x y) := by unfold sameEnds; infer_instance

def checked (i x p : Nat) :=
  each p fun t => decide (Middle.upper ten (orbit 10 x t) 0 = rise (advance i t))

theorem confirmed {i x p : Nat} (small : i < 17) (pos : 0 < x) (ok : checked i x p = true) :
    follows i x p := by
  refine ⟨small,pos,?_⟩
  intro t lt
  exact of_decide_eq_true (atLt ok lt)

theorem switch :
    follows 13 1006650 11 ∧ advance 13 11 = 13 ∧
    orbit 10 1006650 11 = 10476996750 ∧ sameEnds 1006650 10476996750 ∧
    follows 2 10476996750 12 ∧ advance 2 12 = 2 ∧
    orbit 10 10476996750 12 = 10474201014750 ∧ sameEnds 10476996750 10474201014750 := by
  refine ⟨confirmed (by decide) (by decide) (by decide +kernel), ?_⟩
  refine ⟨by decide, by decide +kernel, by decide +kernel,
    confirmed (by decide) (by decide) (by decide +kernel), ?_⟩
  decide +kernel

#print axioms samePhase
#print axioms alternating
#print axioms inside
#print axioms switch
end DecimalPhase
