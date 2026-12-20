import CardsThree

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsThree
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000

theorem part1 : scan (.fork 15 deck) 1 3 3 f1 1 1 1 = true := by decide +kernel
theorem part2 : scan (.fork 15 deck) 1 3 3 f2 1 2 2 = true := by decide +kernel
theorem part3 : scan (.fork 15 deck) 1 3 3 f3 1 3 3 = true := by decide +kernel
theorem part4 : scan (.fork 15 deck) 1 3 3 f4 1 4 4 = true := by decide +kernel
theorem part5 : scan (.fork 15 deck) 1 3 3 f5 1 5 5 = true := by decide +kernel
theorem part6 : scan (.fork 15 deck) 1 3 3 f6 1 6 6 = true := by decide +kernel
theorem part7 : scan (.fork 15 deck) 1 3 3 f7 1 7 7 = true := by decide +kernel
theorem part8 : scan (.fork 15 deck) 1 3 3 f8 1 8 8 = true := by decide +kernel
theorem part9 : scan (.fork 15 deck) 1 3 3 f9 1 9 9 = true := by decide +kernel
theorem part10 : scan (.fork 15 deck) 1 3 3 f10 1 10 10 = true := by decide +kernel
theorem part12 : scan (.fork 15 deck) 1 3 3 f12 1 12 12 = true := by decide +kernel
theorem part13 : scan (.fork 15 deck) 1 3 3 f13 1 13 13 = true := by decide +kernel
theorem part14 : scan (.fork 15 deck) 1 3 3 f14 1 14 14 = true := by decide +kernel
theorem part15 : scan (.fork 15 deck) 1 3 3 f15 1 15 15 = true := by decide +kernel
theorem part16 : scan (.fork 15 deck) 1 3 3 f16 1 16 16 = true := by decide +kernel
theorem part18 : scan (.fork 15 deck) 1 3 3 f18 1 18 18 = true := by decide +kernel

theorem checked : Valid 1 3 3 15 deck := by
  apply all18
  · apply takeCell
    · decide +kernel
    · exact part1
  · apply takeCell
    · decide +kernel
    · exact part2
  · apply takeCell
    · decide +kernel
    · exact part3
  · apply takeCell
    · decide +kernel
    · exact part4
  · apply takeCell
    · decide +kernel
    · exact part5
  · apply takeCell
    · decide +kernel
    · exact part6
  · apply takeCell
    · decide +kernel
    · exact part7
  · apply takeCell
    · decide +kernel
    · exact part8
  · apply takeCell
    · decide +kernel
    · exact part9
  · apply takeCell
    · decide +kernel
    · exact part10
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part12
  · apply takeCell
    · decide +kernel
    · exact part13
  · apply takeCell
    · decide +kernel
    · exact part14
  · apply takeCell
    · decide +kernel
    · exact part15
  · apply takeCell
    · decide +kernel
    · exact part16
  · decide +kernel
  · apply takeCell
    · decide +kernel
    · exact part18

#print axioms FourPhase.Prefix.Numeric.CardsThree.checked
end FourPhase.Prefix.Numeric.CardsThree
