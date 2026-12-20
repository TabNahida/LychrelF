import DecimalAll

namespace FourPhase.Orbit
open Ordinary

theorem nine_path :
    orbit 10 9 1 = 18 ∧ orbit 10 9 2 = 99 ∧ orbit 10 9 3 = 198 ∧
    orbit 10 9 4 = 1089 ∧ orbit 10 9 5 = 10890 := by
  simp [orbit,rev,revAcc]

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
theorem nine_counts :
    gain 9 5 = 4 ∧ misses 9 5 = 5 ∧ hits 9 5 = 1 ∧ including 9 5 = 2 := by
  simp [gain,misses,hits,including,hit,cost,next,orbit,rev,revAcc,Ordinary.width,view]
  decide +kernel

/-- Simultaneous equality on the actual orbit of 9. -/
theorem attain :
    misses 9 5 + 70*gain 9 5 = 35*5 + 110 ∧
    hits 9 5 + 4*gain 9 5 = 2*5 + 7 ∧ including 9 5 + 4*gain 9 5 = 2*5 + 8 := by
  have := nine_counts
  omega

theorem sharp_constants {d h i : Nat}
    (bound : ∀ n t, 0 < n →
      misses n t + 70*gain n t ≤ 35*t + d ∧
      hits n t + 4*gain n t ≤ 2*t + h ∧ including n t + 4*gain n t ≤ 2*t + i) :
    110 ≤ d ∧ 7 ≤ h ∧ 8 ≤ i := by
  have := bound 9 5 (by decide)
  have := attain
  omega

#print axioms FourPhase.Orbit.nine_path
#print axioms FourPhase.Orbit.nine_counts
#print axioms FourPhase.Orbit.attain
#print axioms FourPhase.Orbit.sharp_constants
end FourPhase.Orbit
