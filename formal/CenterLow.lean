import CenterBank

namespace DecimalObstruction
set_option maxRecDepth 20000
set_option maxHeartbeats 140000000

theorem test0 : digitTest 0=true := by decide +kernel
theorem test1 : digitTest 1=true := by decide +kernel
theorem test2 : digitTest 2=true := by decide +kernel
theorem test3 : digitTest 3=true := by decide +kernel
theorem test4 : digitTest 4=true := by decide +kernel

#print axioms test4
end DecimalObstruction
