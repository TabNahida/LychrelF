import CenterBank

namespace DecimalObstruction
set_option maxRecDepth 20000
set_option maxHeartbeats 140000000

theorem test5 : digitTest 5=true := by decide +kernel
theorem test6 : digitTest 6=true := by decide +kernel
theorem test7 : digitTest 7=true := by decide +kernel
theorem test8 : digitTest 8=true := by decide +kernel
theorem test9 : digitTest 9=true := by decide +kernel

#print axioms test9
end DecimalObstruction
