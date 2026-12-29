import DecimalFront

/-! An end of a run may advance no more than five places per three
width gains, apart from the potential at the last time. Include an
artificial cut inside a run as well as the true end. -/
namespace DecimalCrowds
open DecimalTypical (Frame after head loss)

def valid (d : Frame) : Prop := d.a ≤ 18 ∧ d.b ≤ 18 ∧ d.c ≤ 18

structure Gauge (v : Nat → Frame → Nat) : Prop where
  span : ∀ q d, 0 < q → q ≤ 18 → valid d → v q d ≤ 6
  step : ∀ q d h u, 0 < q → q ≤ 18 → valid d → h ≤ 1 → u ≤ 1 →
    let g := (q+h)/10
    3*loss g d u + v q d ≤ 5*g + v (head q h) (after g d u)

end DecimalCrowds
