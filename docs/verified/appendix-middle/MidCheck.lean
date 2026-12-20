import MidCost

/-! Check all edges in the kernel. -/
namespace FourPhase.Middle
set_option maxRecDepth 18000
set_option maxHeartbeats 96000000

theorem part1 : scan 1 = true := by decide +kernel
theorem part2 : scan 2 = true := by decide +kernel
theorem part3 : scan 3 = true := by decide +kernel
theorem part4 : scan 4 = true := by decide +kernel
theorem part5 : scan 5 = true := by decide +kernel
theorem part6 : scan 6 = true := by decide +kernel
theorem part7 : scan 7 = true := by decide +kernel
theorem part8 : scan 8 = true := by decide +kernel
theorem part9 : scan 9 = true := by decide +kernel
theorem part10 : scan 10 = true := by decide +kernel
theorem part11 : scan 11 = true := by decide +kernel
theorem part12 : scan 12 = true := by decide +kernel
theorem part13 : scan 13 = true := by decide +kernel
theorem part14 : scan 14 = true := by decide +kernel
theorem part15 : scan 15 = true := by decide +kernel
theorem part16 : scan 16 = true := by decide +kernel
theorem part17 : scan 17 = true := by decide +kernel
theorem part18 : scan 18 = true := by decide +kernel

theorem checked : Checks := by
  change [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18].all scan = true
  simp only [List.all_cons,List.all_nil,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14,part15,part16,part17,part18]
  <;> rfl

#print axioms FourPhase.Middle.checked
end FourPhase.Middle
