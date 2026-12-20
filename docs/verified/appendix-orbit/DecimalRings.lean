import DecimalVisits
import DecimalPairs

/-! Attainment on the three-pair transition graph. The deeper carry bit
    is free. These two finite rings do not claim realizable integer orbits. -/
namespace FourPhase.Triple
def decode (k : Nat) : Triple := ⟨k/2/361+1, k/2/19%19, k/2%19⟩

def walks : List Nat → Triple → Bool
  | [], _ => false
  | i :: l, start =>
    let next := (decode i).move (i%2)
    i < 12996 && match l with
    | [] => next == start
    | j :: m => next == decode j && walks (j :: m) start

def closes (l : List Nat) := walks l (decode (l.headD 0))

def growth (l : List Nat) := (l.map fun i => (decode i).inc (i%2)).sum
def losses (l : List Nat) (f : Triple → Triple → Nat) :=
  (l.map fun i => f (decode i) ((decode i).move (i%2))).sum

def long : List Nat := [5520,11726,5523,11732,5529,11742,5559,11804,5604,11875,5698,12080,5534,11752,5568,11820,5640,11966,5415,11912,5339,11418,4836,10358,4082,8850,2494,5708,12102,5557,11800,5600,11886,5690,12065,5519,11724]
def short : List Nat := [2318,5358,11438,4878,10442,4170,9025]

set_option maxRecDepth 16000
theorem outside_cycle :
    closes long = true ∧ long.length = 37 ∧ growth long = 18 ∧ losses long toll = 35 := by
  decide +kernel

theorem matched_cycle :
    closes short = true ∧ short.length = 7 ∧ growth short = 3 ∧ losses short mirror = 2 := by
  decide +kernel

end FourPhase.Triple

namespace FourPhase
theorem Shape.congruences (s : Shape) {p g : Nat} (z : s.Returns p g) :
    p%2 = 0 ∧ (6 ∣ p → 3 ∣ g) ∧ (2*g = p → 72 ∣ p ∧ 36 ∣ g) := by
  obtain ⟨r,c⟩ := Ends.necessary (s.to_ends z)
  have a := r.periodic_digit 0 c
  exact ⟨a.1,a.2.1,r.maximal c⟩

#print axioms FourPhase.Triple.outside_cycle
#print axioms FourPhase.Triple.matched_cycle
#print axioms FourPhase.Shape.congruences
end FourPhase
