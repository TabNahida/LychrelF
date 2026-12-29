import ResetPass

namespace DecimalReset
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (neutral)
set_option maxHeartbeats 2400000
variable {d b i j k u v x y q r p z h l m n t : Nat}


set_option maxRecDepth 131072
set_option maxHeartbeats 20000000

/-- The sum becomes nine at the last possible time. -/
theorem tight : Trigger 99279990000450020001 7 0 ∧
    Q 99279990000450020001 7 6=14 ∧ Q 99279990000450020001 7 7=9 := by
  unfold Trigger Read
  decide +kernel

/-- Only the reading at time three changes. The growth bits agree. -/
theorem switch :
    let z := 906999017001001
    Read z 6 0 10 1 ∧ Read z 6 1 1 0 ∧ Read z 6 2 1 0 ∧ Read z 6 3 1 0 ∧
    Read z 6 4 1 1 ∧ Read z 6 5 10 1 ∧ Read z 6 6 1 0 ∧ Read z 6 7 10 1 ∧
    F 99279990000450020001 7=10 ∧ Q z 6 7=2 := by
  unfold Read
  decide +kernel

end DecimalReset
