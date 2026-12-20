import DecimalWalk
import DecimalBound

/-! Strict lower bound on the density of length increases for any period. -/
namespace FourPhase
open Graph Graph.Chart

deriving instance DecidableEq for Graph.Arc

theorem initial : Triangle book 172 237 720 := by
  unfold Triangle
  decide +kernel

theorem Tape.strict (r : Tape) {p g : Nat} (z : r.Cycle p g) : p < 4*g := by
  have b := r.lower_growth z
  have n : p ≠ 4*g := fun eq => sharp certified initial r g (eq ▸ z)
  omega

theorem Ends.strict {s : Ends} {p g : Nat} (h : s.Returns p g) : p < 4*g := by
  obtain ⟨r,c⟩ := Ends.necessary h
  exact r.strict c

/-- The ends need not have the same length or be primitive. The repeated
    digit can change between phases. The period need not be minimal. -/
theorem Shape.strict (a : Shape) {p g : Nat} (h : a.Returns p g) : p < 4*g :=
  Ends.strict (a.to_ends h)

#print axioms FourPhase.initial
#print axioms FourPhase.Tape.strict
#print axioms FourPhase.Ends.strict
#print axioms FourPhase.Shape.strict
end FourPhase
