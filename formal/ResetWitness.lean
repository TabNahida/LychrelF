import ResetStop

namespace DecimalReset
open DecimalSignal (first second)
set_option maxHeartbeats 25000000
set_option maxRecDepth 131072

/-- No change to the unconstrained middle extends any of these runs. -/
theorem first_79 : Stops first 79 106 :=
  test_ok (x:=first) (j:=78) (n:=106) (by decide +kernel)

theorem first_80 : Stops first 80 108 :=
  test_ok (x:=first) (j:=79) (n:=108) (by decide +kernel)

theorem first_81 : Stops first 81 110 :=
  test_ok (x:=first) (j:=80) (n:=110) (by decide +kernel)

theorem second_79 : Stops second 79 106 :=
  test_ok (x:=second) (j:=78) (n:=106) (by decide +kernel)

theorem second_80 : Stops second 80 108 :=
  test_ok (x:=second) (j:=79) (n:=108) (by decide +kernel)

theorem second_81 : Stops second 81 110 :=
  test_ok (x:=second) (j:=80) (n:=110) (by decide +kernel)

end DecimalReset
