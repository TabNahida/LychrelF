import SignalRead

namespace DecimalSignal
open DecimalStrip (O W ten cut)
set_option maxHeartbeats 1400000
set_option maxRecDepth 131072
variable {i j x y n r b : Nat} {u v : Nat → Nat} {m : Int}

set_option maxHeartbeats 16000000

/-- Digits at positions 79 and 80 are counted from the outside, starting
at 0. Both inputs have 202 digits. The bit at time i is stored at 2^i. -/
def first : Nat := 8709362380468428389999999699995930994399999999999999999999999999999999999999999999919993950739790000000000003000040690056000000000000000000000000000000000000000000000800060492602099999947257551732539078
def second : Nat := 8709362380468428389999959098919495999399999999999999999999999999999999999999999999593979794939790000000000409010805040006000000000000000000000000000000000000000000004060202050602099999947257551732539078

def left := bitAt 77438907898421511802383331904154
def right := bitAt 57156498294769843630235894303386

theorem first_reading : Observes 2 first 79 left left :=
  details (by decide +kernel)

theorem second_reading : Observes 2 second 79 right right :=
  details (by decide +kernel)

theorem sizes : 0<first ∧ 0<second ∧ W first=202 ∧ W second=202 := by
  simp only [DecimalStrip.Fast.size_eq]
  decide +kernel

end DecimalSignal
