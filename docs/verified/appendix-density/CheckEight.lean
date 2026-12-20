import CardsEight

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsEight
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000


theorem checked : Valid 5 8 1 12 deck := by
  apply all18
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms FourPhase.Prefix.Numeric.CardsEight.checked
end FourPhase.Prefix.Numeric.CardsEight
